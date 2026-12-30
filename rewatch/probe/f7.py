# f7.py BIN N: Use's source map gives lines of Lib (inlined external). Lib is saved with other line numbers while a build that compiled Use still runs; the next build must give the map of a clean build
import os,sys,json,subprocess,tempfile,time
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; B=os.path.abspath(sys.argv[1])
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def rd(p): return open(p).read() if os.path.exists(p) else ''
T=tempfile.mkdtemp(prefix='f7.',dir=H+'/w'); F='@@config({flags: ["-bs-cross-module-opt"]})\n'
lib=lambda n:F+'\n'*n+'external f: int => int = "ff"\nlet twice = a => f(a) + a\n'
def mk(d): w(d+'/rescript.json',json.dumps({'name':'s','sources':'src','package-specs':{'module':'esmodule','in-source':True},'suffix':'.mjs','warnings':{'number':'-a'},'sourceMap':{'enabled':'always','mode':'linked'}})); os.makedirs(d+'/node_modules/@rescript'); os.symlink(RT,d+'/node_modules/@rescript/runtime')
def b(d): p=subprocess.run([B,'build'],cwd=d,capture_output=True,text=True); assert p.returncode==0,p.stderr
big=lambda v:''.join('let f%d = (a, b) => switch a { | Some(x) => x + b * %d | None => b }\n'%(k,k) for k in range(3000))+'let value = %d\n'%v
D=T+'/d'; mk(D); w(D+'/src/Lib.res',lib(0)); w(D+'/src/Use.res',F+'let used = Lib.twice(0)\n'); w(D+'/src/Big.res',big(0)); b(D); bad=hit=0
for i in range(1,int(sys.argv[2])+1):
    w(D+'/src/Big.res',big(i)); w(D+'/src/Use.res',F+'let used = Lib.twice(%d)\n'%i); p=subprocess.Popen([B,'build'],cwd=D,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    while 'ff(%d)'%i not in rd(D+'/src/Use.mjs') and p.poll() is None: time.sleep(.001)
    run=p.poll() is None; w(D+'/src/Lib.res',lib(i)); p.wait(); b(D); m=rd(D+'/src/Use.mjs.map')
    C=T+'/c%d'%i; mk(C); w(C+'/src/Lib.res',lib(i)); w(C+'/src/Use.res',F+'let used = Lib.twice(%d)\n'%i); b(C); hit+=run; bad+=run and m!=rd(C+'/src/Use.mjs.map')
print(os.path.basename(B),os.environ.get('SD_WRONG','-'),'saves in a build',hit,'stale maps',bad)
