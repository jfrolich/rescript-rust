# hk.py OLD NEW: a js-post-build command's output, exit code and environment: the whole output of a build, of the build after it, and of a watcher, on both binaries.
import os,sys,json,subprocess,tempfile,re,time,signal
from par import w
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']
CASE={'silent':'true','stdout':'sh -c "echo out; exit 0"','stderr':'sh -c "echo err >&2"','both, long':'sh -c "seq 1 4000; seq 1 4000 >&2"','exit 3':'sh -c "echo why; exit 3"','no such command':'nosuchcommand_x','killed':'sh -c \'kill -9 $$\'','reads stdin':'cat; echo','no newline':'printf abc','bytes':"printf '\\377\\376x\\n'",'environment':'sh -c "echo [$RESCRIPT_WAITING_BUILDS] | sed s/[0-9][0-9]*/N/g; pwd | sed s,.*/,,"','leaves one running':'(sleep 2 >/dev/null 2>&1 &); echo left','fails for one':'sh -c \'case "$1" in *M3*) exit 1;; esac\' x'}
def go(B,cmd,n,sub):
    T=os.path.realpath(tempfile.mkdtemp(prefix='hk.',dir=H+'/w')); w(T+'/rescript.json',json.dumps({'name':'a','sources':'src','package-specs':[{'module':'esmodule','in-source':True,'suffix':'.mjs'}],'js-post-build':{'cmd':cmd}})); os.makedirs(T+'/node_modules/@rescript'); os.symlink(RT,T+'/node_modules/@rescript/runtime')
    for i in range(n): w(T+'/src/M%d.res'%i,'let c = %d\n'%i)
    z=lambda t:sorted(re.sub(r'\d+\.\d+ ?m?s','T',t.replace(T,'$T')).split('\n')); o=[]
    if sub=='build':
        for _ in 'xy': q=subprocess.run([B,'build'],cwd=T,capture_output=True,timeout=60); o.append((q.returncode,z(q.stdout.decode(errors='replace')),z(q.stderr.decode(errors='replace'))))
    else:
        f=open(T+'/o','w'); p=subprocess.Popen([B,'watch'],cwd=T,stdout=f,stderr=f); time.sleep(1.5); w(T+'/src/M0.res','let c = 99\n'); time.sleep(1.5); p.terminate(); p.wait(); o.append((p.returncode,z(open(T+'/o',errors='replace').read())))
    return o
A,B=[os.path.abspath(x) for x in sys.argv[1:3]]; bad=0
for k,c in CASE.items():
    for n,sub in((1,'build'),(40,'build'),(5,'watch')):
        a,b=go(A,c,n,sub),go(B,c,n,sub); bad+=a!=b
        if a!=b: print('DIFFERENT',k,n,sub,str(a)[:500],'\n   NEW',str(b)[:500],flush=True)
    print(k,'exit',[x[0] for x in b] if sub=='build' else '', [x[0] for x in go(B,c,5,'build')],flush=True)
print('HKDONE',len(CASE)*3,'compared,',bad,'different')
