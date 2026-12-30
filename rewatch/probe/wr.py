# wr.py BIN...: a watcher on the outer project, which also has project r1 in it; both use package p. p is edited, the watcher compiles; then r1 is built by hand.
# seq: 1 = build r1, e = edit A, d = delete B, n = make B (a new source), then always: build r1 and compare with the text
import os,sys,json,subprocess,tempfile,time,signal,re
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; os.makedirs(H+'/w',exist_ok=True)
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def rd(p): return open(p).read() if os.path.exists(p) else None
def go(B,seq):
    T=tempfile.mkdtemp(prefix='wr.',dir=H+'/w'); D=T+'/r1'; v=1
    conf=lambda d,n,m,s:w(d+'/rescript.json',json.dumps({'name':n,'sources':'src','dependencies':['p'],'package-specs':{'module':m,'in-source':True},'suffix':s}))
    w(T+'/p/rescript.json','{"name":"p","sources":"src"}'); w(T+'/p/src/A.res','let c = 1\n'); w(T+'/p/src/B.res','let b = 1\n')
    for d,n,m,s in ((T,'r0','esmodule','.mjs'),(D,'r1','commonjs','.cjs')): conf(d,n,m,s); w(d+'/src/%s.res'%n.upper(),'Console.log(A.c)\n'); os.makedirs(d+'/node_modules/@rescript'); os.symlink(RT,d+'/node_modules/@rescript/runtime'); os.symlink(T+'/p',d+'/node_modules/p')
    n=lambda f:(re.findall(r'c = (\w+)',rd(T+'/p/src/'+f) or '') or ['none'])[0]
    b=lambda:subprocess.run([B,'build'],cwd=D,capture_output=True,text=True).returncode
    if seq[0]=='0': b(); subprocess.run([B,'build'],cwd=T,capture_output=True); seq=seq[1:]
    L=open(T+'/log','w'); P=subprocess.Popen([B,'watch'],cwd=T,stdout=L,stderr=L)
    while 'inished' not in rd(T+'/log'): time.sleep(.03)
    time.sleep(.5); r=[]
    for s in seq:
        if s=='1': b()
        elif s=='e':
            v+=1; w(T+'/p/src/A.res','let c = %d\n'%v); t=time.time()
            while n('A.mjs')!=str(v) and time.time()-t<8: time.sleep(.02)
            time.sleep(.5)
        elif s=='x': # an edit, and r1 is built at once, beside the watcher
            v+=1; w(T+'/p/src/A.res','let c = %d\n'%v); time.sleep(float(os.environ.get('GAP','0.02'))); b(); time.sleep(1)
        elif s=='d': os.remove(T+'/p/src/B.res'); time.sleep(1.2)
        elif s=='n': w(T+'/p/src/B.res','let b = 2\n'); time.sleep(1.2)
    b(); a='r1 right' if n('A.cjs')==str(v) else 'r1 STALE (%s, source %d)'%(n('A.cjs'),v); b(); a+='' if n('A.cjs')==str(v) else ', STALE after one more build'
    if not os.path.exists(T+'/p/src/B.res') and any(os.path.exists(T+'/p/src/B.'+x) for x in('mjs','cjs')): a+=', files of B left'
    P.send_signal(signal.SIGINT); P.wait(10); b(); a+='; watcher stopped: '+('right' if n('A.cjs')==str(v) else 'STALE'); return a
for B in sys.argv[2:]:
    for q in sys.argv[1].split(','): print(B.split('/')[-1] if 'rel' in B else B[-30:],q,go(os.path.abspath(B),q),sep=' | ',flush=True)
