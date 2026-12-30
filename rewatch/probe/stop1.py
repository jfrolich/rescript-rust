# stop1.py BIN...: ONE root. Build 1 is stopped (SIGSTOP) after it wrote M<k> but before X, whose text it has read; X is saved; build 2 runs
# (6 s at most while 1 stands; waits when the lock is held); build 1 goes on. Is X.mjs the saved text? No hook, no build started by a build.
# Control: the same steps with build 1 run to its end before the save.
import os,sys,subprocess,json,time,tempfile,re,signal
H=os.path.dirname(os.path.abspath(__file__))+'/w'; RT=os.environ['RESCRIPT_RUNTIME']; N=400
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def rd(p):
    try: return open(p).read()
    except OSError: return ''
def go(B,start,control):
    T=os.path.realpath(tempfile.mkdtemp(prefix='stop1.',dir=H))
    os.makedirs(T+'/node_modules/@rescript'); os.symlink(RT,T+'/node_modules/@rescript/runtime')
    w(T+'/package.json','{"name":"s","type":"module"}')
    w(T+'/rescript.json',json.dumps({'name':'s','sources':'src','package-specs':{'module':'esmodule','in-source':True},'suffix':'.mjs'}))
    body=''.join('let f%d = (x: int) => switch x { | 0 => 1 | n => n * %d }\n'%(j,j) for j in range(60))
    def mods(tag):
        for i in range(N): w(T+'/src/M%d.res'%i,('let v = M%d.v + 1\n'%(i-1) if i else 'let v = 1\n')+body+'let t%s = %s\n'%(tag,'1' if tag=='a' else '"s"'))
    x=lambda s:w(T+'/src/X.res','let x = "%s"\nlet a = M%d.v\n'%(s,N-1))
    v=lambda:(re.findall(r'"(v\d)"',rd(T+'/src/X.mjs')) or ['none'])[0]
    b=lambda:subprocess.run([B,'build'],cwd=T,capture_output=True,text=True,timeout=60)
    n=lambda o:(re.findall(r'Compiled (\d+)',o.stdout+o.stderr) or ['-'])[0]
    mods('a'); x('v0')
    if start=='built': assert b().returncode==0; mods('b')
    x('v1'); seen=T+'/src/M20.mjs'; was=rd(seen)
    p=subprocess.Popen([B,'build'],cwd=T,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if control: p.wait(60)
    else:
        t=time.time()
        while rd(seen)==was and p.poll() is None and time.time()-t<20: pass
        if p.poll() is not None: return 'too late'
        os.kill(p.pid,signal.SIGSTOP)
    at=v(); x('v2'); time.sleep(.05)
    q=subprocess.Popen([B,'build'],cwd=T,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    t=time.time()
    while q.poll() is None and time.time()-t<6: time.sleep(.02)
    alone=q.poll() is not None; mid=v()
    if not control: os.kill(p.pid,signal.SIGCONT)
    op=p.communicate(timeout=60)[0]; oq=q.communicate(timeout=60)[0]; out=[v()]
    for _ in 'ab': o=b(); out.append(n(o)+' '+v())
    return 'X at stop %s | build 2 ended meanwhile %s, X then %s | exits %s %s | after both, +1, +2: %s'%(at,alone,mid,p.returncode,q.returncode,out)
for B in map(os.path.abspath,sys.argv[1:]):
    subprocess.run([B,'--version'],capture_output=True)
    for start in('fresh','built'):
        for c in(True,False): print('/'.join(B.split('/')[-2:]),start,'control' if c else 'stopped','|',go(B,start,c),flush=True)
