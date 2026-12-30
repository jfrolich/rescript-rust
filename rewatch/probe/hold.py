# hold.py BIN...: two roots a, b with ONE layout build package p at once. b reads X v1 and is stopped (SIGSTOP) before it writes X.mjs; X is saved as v2;
# a writes X.mjs (v2) and is stopped before it records; b goes on: X.mjs v1, record; a goes on: record. Then each root builds again: is X.mjs v2?
import os,sys,json,subprocess,tempfile,time,signal,re,sqlite3
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; N=int(os.environ.get('N','400'))
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def rd(p):
    try: return open(p).read()
    except OSError: return ''
def go(B,how,lay2='.mjs'):
    T=os.path.realpath(tempfile.mkdtemp(prefix='hold.',dir=H+'/w')); P=T+'/p/src/'
    w(T+'/p/rescript.json','{"name":"p","sources":"src"}')
    for i in range(N): w(P+'C%d.res'%i,'let c = %s\n'%('1' if i==0 else 'C%d.c + 1'%(i-1)))
    w(P+'X.res','let x = "v1"\nlet d = C%d.c\n'%(N-1))
    for r,s in(('a','.mjs'),('b',lay2)):
        w(T+'/%s/rescript.json'%r,json.dumps({'name':r,'sources':'src','dependencies':['p'],'package-specs':{'module':'esmodule','in-source':True},'suffix':s}))
        os.makedirs(T+'/%s/node_modules/@rescript'%r); os.symlink(T+'/p',T+'/%s/node_modules/p'%r); os.symlink(RT,T+'/%s/node_modules/@rescript/runtime'%r)
        for i in range(N if r=='a' else 1): w(T+'/%s/src/R%s%d.res'%(r,r,i),'let c = %s\n'%('X.x' if i==0 else 'R%s%d.c'%(r,i-1)))
    J=P+'X.mjs'; JB=P+'X'+lay2; jb=lambda i:P+'C%d%s'%(i,lay2)
    def b(r):
        q=subprocess.run([B,'build'],cwd=T+'/'+r,capture_output=True,text=True); o=q.stdout+q.stderr; return q.returncode,(re.findall(r'Compiled (\d+)',o) or ['-'])[0]
    if how!='none':
        b('a'); b('b'); time.sleep(.05)
        for f in os.listdir(P):
            if f.endswith('js'): os.remove(P+f)
        if how=='cleaned': w(T+'/p/rescript.json','{"name":"p","sources":"src"} ')
        else: w(P+'C0.res','let c = 2\n')
        if how=='failed': w(T+'/a/src/Bad.res','let z: int = "no"\n')
    start=lambda r:subprocess.Popen([B,'build'],cwd=T+'/'+r,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    def hold(p,c):
        t=time.time()
        while not c():
            if p.poll() is not None or time.time()-t>40: return False
        p.send_signal(signal.SIGSTOP); time.sleep(.05); return True
    pb=start('b')
    if not hold(pb,lambda:os.path.exists(jb(5))): return 'b not held'
    if os.path.exists(JB): pb.send_signal(signal.SIGCONT); pb.wait(); return 'b too late'
    w(P+'X.res','let x = "v2"\nlet d = C%d.c\n'%(N-1))
    pa=start('a')
    if not hold(pa,lambda:'v2' in rd(J)): pb.send_signal(signal.SIGCONT); pb.wait(); return 'a not held'
    if how=='failed': # that was the first pass: hold it again when the retry with locations has written the file
        os.remove(J); pa.send_signal(signal.SIGCONT)
        if not hold(pa,lambda:'v2' in rd(J)): pb.send_signal(signal.SIGCONT); pb.wait(); return 'retry not held (exit %s)'%pa.returncode
    db=T+'/p/lib/rescript/rescript.sqlite'
    st=os.path.exists(db) and os.stat(db).st_mtime_ns
    pb.send_signal(signal.SIGCONT); ob=pb.communicate()[0]; mid='v1' in rd(JB); wrote=st!=(os.path.exists(db) and os.stat(db).st_mtime_ns)
    early=pa.poll(); pa.send_signal(signal.SIGCONT); oa=pa.communicate()[0]
    if how=='failed': os.remove(T+'/a/src/Bad.res')
    out=[]
    for r in 'aabb':
        c=b(r); out.append((r,)+c+('v2' if 'v2' in rd(J if r=='a' else JB) else 'STALE',))
    return 'b wrote v1 %s, b recorded while a was held %s, exits %s %s | %s'%(mid,wrote,pb.returncode,pa.returncode,out)
if __name__=='__main__':
    for B in sys.argv[1:]:
        print('##',B.split('/')[-1],flush=True)
        for how in os.environ.get('HOW','none cleaned record failed').split():
            for l in('.mjs','.cjs'): print(' ',how,l,'|',go(os.path.abspath(B),how,l),flush=True)
