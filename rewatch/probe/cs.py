# cs.py BIN ROUNDS SEED [warm]: a check is stopped (SIGSTOP) at a random moment, a whole build of a consistent edit (int <-> string everywhere) runs, the check goes on.
# Both states are free of errors, so the check must exit 0. `warm`: the edit is undone again before it goes on, so sources are as at the start but the records are new.
import os,sys,json,random,subprocess,tempfile,time,signal,collections
from par import w
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; B=os.path.abspath(sys.argv[1]); N=int(os.environ.get('N','150')); r=random.Random(int(sys.argv[3])); warm=sys.argv[4:]==['warm']
T=os.path.realpath(tempfile.mkdtemp(prefix='cs.',dir=H+'/w')); w(T+'/p/rescript.json','{"name":"p","sources":"src"}'); w(T+'/a/rescript.json',json.dumps({'name':'a','sources':'src','dependencies':['p'],'package-specs':{'module':'esmodule','in-source':True},'suffix':'.mjs'}))
os.makedirs(T+'/a/node_modules/@rescript'); os.symlink(RT,T+'/a/node_modules/@rescript/runtime'); os.symlink(T+'/p',T+'/a/node_modules/p')
def put(s):
    v='"x"' if s else '1'; t='string' if s else 'int'
    for i in range(N): w(T+'/p/src/P%d.res'%i,('let c: %s = %s\n'%(t,v) if i<4 else 'let c: %s = P%d.c\n'%(t,(i-1)//2 if i%2 else i-4))+'let z = %d\n'%s)
    for i in range(20): w(T+'/a/src/A%d.res'%i,'let c: %s = P%d.c\n'%(t,N-1-i))
def bld(): q=subprocess.run([B,'build'],cwd=T+'/a',capture_output=True,text=True); assert q.returncode==0,q.stdout+q.stderr
st=0; put(0); bld(); t=time.time(); subprocess.run([B,'build','--check-only'],cwd=T+'/a',capture_output=True); full=time.time()-t; C=collections.Counter(); ex=''
for k in range(int(sys.argv[2])):
    edited=r.random()<.5  # does the check start with changed sources?
    if edited and not warm: st^=1; put(st)
    q=subprocess.Popen([B,'-vv','build','--check-only'],cwd=T+'/a',stdout=open(T+'/o','w'),stderr=subprocess.STDOUT); time.sleep(r.uniform(0,full*(2.5 if edited else 1.1)))
    if q.poll() is not None: C['ended before']+=1; bld(); continue
    q.send_signal(signal.SIGSTOP)
    if edited and not warm: bld()
    st^=1; put(st); bld()
    if warm: st^=1; put(st); bld()
    q.send_signal(signal.SIGCONT); q.wait(60); o=open(T+'/o',errors='replace').read(); again=o.count('checking again'); C['stopped']+=1; C['started again']+=again>0; C['exit %d%s'%(q.returncode,'' if again else ' (not started again)')]+=1
    if q.returncode and not ex: ex=[l for l in o.split('\n') if 'rror' in l or 'has type' in l][:3]
print(os.path.basename(B),'warm' if warm else '','full %.2f s'%full,dict(C),ex,flush=True)
