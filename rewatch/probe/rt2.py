# rt.py OLD NEW FROM TO: packages p and q used by two or three roots (one can be a dependency of another, one can be reached through a symlink);
# the same random steps with both binaries. After each build: the files of the root that was built = a clean build from that root, and every root's program still runs.
import os,sys,json,random,subprocess,tempfile,time,collections,shutil,re
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; NODE=shutil.which('node') or '/opt/homebrew/bin/node'; ENV=dict(os.environ,NO_COLOR='1'); os.makedirs(H+'/w',exist_ok=True)
BIN=[os.path.abspath(x) for x in sys.argv[1:3]]
KIND={'mjs':('esmodule',True,'.mjs'),'cjs':('commonjs',True,'.cjs'),'es6':('esmodule',False,'.mjs'),'js':('commonjs',False,'.js')}
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def wipe(d):
    assert os.path.realpath(d).startswith(os.path.realpath(H)+'/w/')
    for a,ds,fs in os.walk(d,topdown=False):
        for f in fs: os.remove(a+'/'+f)
        for x in ds: os.remove(a+'/'+x) if os.path.islink(a+'/'+x) else os.rmdir(a+'/'+x)
    os.rmdir(d)
def files(S):
    F={}
    for k,(m,ins,suf) in ((k,KIND[S['kind'][k]]) for k in S['roots']):
        deps=['p','q']+(['r0'] if S['dep'] and k!='r0' and 'r0' in S['roots'] else []); c={'name':k,'sources':'src','dependencies':deps,'package-specs':{'module':m,'in-source':ins},'suffix':suf}
        if S['maps'].get(k): c['sourceMap']={'enabled':'always','mode':'linked'}
        F[k+'/rescript.json']=json.dumps(c)+' '*S['sp'].get(k,0); F[k+'/src/%s.res'%k.upper()]='Console.log(P1.c)\nConsole.log(Q1.d())\n'
    F['p/rescript.json']='{"name":"p","sources":"src"%s}'%(',"compiler-flags":["-bs-cross-module-opt"]' if S['x'] else ''); F['q/rescript.json']='{"name":"q","sources":"src","dependencies":["p"]%s}'%(',"compiler-flags":["-bs-cross-module-opt"]' if S['x'] else '')
    F['p/src/P1.res']='let c = %s\nlet f = x => x + %d\n'%(S['c'],S['n']); F['q/src/Q1.res']='let d = () => (P1.c, P1.f(%d))\n'%S['m']
    if S['g']: F['p/src/P2.res']='let g = %d\n'%S['g']
    if S['bad']: F['q/src/Q2.res']='let z: int = %s\n'%('"no"' if S['bad']==1 else '(')
    return F
def link(T,S):
    for k in S['roots']:
        n=T+'/'+k+'/node_modules'
        if not os.path.isdir(n): os.makedirs(n+'/@rescript'); os.symlink(RT,n+'/@rescript/runtime'); [os.symlink('../../'+x,n+'/'+x) for x in ('p','q','r0') if x!=k]
    for x in ('q',):
        n=T+'/q/node_modules'
        if not os.path.isdir(n): os.makedirs(n); os.symlink('../../p',n+'/p')
def sync(T,F,old):
    for f in old:
        if f not in F and os.path.exists(T+'/'+f): os.remove(T+'/'+f)
    for f,t in F.items():
        if old.get(f)!=t: w(T+'/'+f,t)
def build(b,d):
    p=subprocess.run([b,'build'],cwd=d,env=ENV,capture_output=True,text=True,timeout=90); o=p.stdout+p.stderr; m=re.findall(r'Compiled (\d+)',o); return p.returncode,'panicked' in o,(m or ['-'])[0]
def outs(T):
    r={}
    for a,ds,fs in os.walk(T):
        ds[:]=[x for x in ds if x not in('node_modules','rescript')]
        for f in fs:
            if f.endswith(('.mjs','.cjs','.js','.map')): r[os.path.relpath(a+'/'+f,T)]=open(a+'/'+f).read()
    return r
def run(T,k,S):
    m,ins,suf=KIND[S['kind'][k]]; f=T+'/'+k+('/' if ins else '/lib/%s/'%('es6' if m=='esmodule' else 'js'))+'src/'+k.upper()+suf
    if not os.path.exists(f): return 'NOT BUILT'
    p=subprocess.run([NODE,f],capture_output=True,text=True); return p.stdout.strip().replace('\n',' ') if p.returncode==0 else 'FAILS'
def one(s):
    r=random.Random(s); n=r.choice([1,2,2,2,3,3]); ks=r.sample(list(KIND),3) if r.random()<.75 else [r.choice(list(KIND))]*3
    S={'roots':['r%d'%i for i in range(n)],'kind':{'r%d'%i:ks[i] for i in range(3)},'dep':r.random()<.3 and n>1,'maps':{},'sp':{},'x':r.random()<.5,'c':'1','n':1,'m':1,'g':0,'bad':0}; tot=collections.Counter()
    T=[tempfile.mkdtemp(prefix='r%d.'%s,dir=H+'/w') for _ in BIN]; F={}; hist=['%s dep=%s x=%s'%({k:S['kind'][k] for k in S['roots']},S['dep'],S['x'])]; res=[]; built=set(); moved=0
    G=files(S); [sync(t,G,F) for t in T]; [link(t,S) for t in T]; F=G; n=0
    for step in range(r.randint(4,10)):
        if step:
            for _ in range(r.choice([0,1,1,2])):
                k=r.choice(['c','c','type','n','m','add','del','kind','sp','maps','touchp','rm','mv','flags','bad','bad','ok','ok','check']); q=r.choice(S['roots'])
                if k=='c': S['c']=str(int(S['c'])+1) if S['c'].isdigit() else S['c'][:-1]+'z"'
                elif k=='type': S['c']='"s"' if S['c'].isdigit() else '5'
                elif k in'nm': S[k]+=1
                elif k=='add': S['g']+=1
                elif k=='del': S['g']=0
                elif k=='kind' and r.random()<.5: S['kind'][q]=r.choice(list(KIND)); built.discard(q)
                elif k=='sp' : S['sp'][q]=S['sp'].get(q,0)^1
                elif k=='maps' and r.random()<.4: S['maps'][q]=not S['maps'].get(q)
                elif k=='bad': S['bad']=r.choice([1,1,2])
                elif k=='ok': S['bad']=0
                elif k=='flags': S['x']=not S['x']
                elif k=='check':
                    G=files(S); [sync(t,G,F) for t in T]; F=G; [subprocess.run([b,'build','--check-only'],cwd=t+'/'+q,env=ENV,capture_output=True) for t,b in zip(T,BIN)]
                elif k=='touchp': [os.utime(t+'/'+q+'/rescript.json') for t in T]
                elif k=='rm' and len(S['roots'])>1 and q!='r0' and r.random()<.5: S['roots'].remove(q); built.discard(q); [os.rename(t+'/'+q,t+'/gone%d'%step) for t in T]; F={a:b for a,b in F.items() if not a.startswith(q+'/')}
                elif k=='mv' and r.random()<.6: # the root is somewhere else now: a new folder with a symlink of the old name or the other way round
                    if any(os.path.islink(t+'/'+q) for t in T): continue
                    moved+=1; [(os.rename(t+'/'+q,t+'/real%d'%moved),os.symlink('real%d'%moved,t+'/'+q)) for t in T]
                else: continue
                hist.append(k+' '+q)
            G=files(S); [sync(t,G,F) for t in T]; F=G
        q=r.choice(S['roots']); hist.append('BUILD '+q); n+=1; C=tempfile.mkdtemp(prefix='c.',dir=H+'/w'); sync(C,F,{}); link(C,S); y=build(BIN[1],C+'/'+q); v=outs(C); built.add(q); lab=[]
        for t,b in zip(T,BIN):
            x=build(b,t+'/'+q); u=outs(t); u={re.sub(r'^real\d+/',q+'/',a):z for a,z in u.items()}; e=[]
            if x[1]: e.append('PANIC')
            if x[0]!=y[0]: e.append('EXIT %d/%d'%(x[0],y[0]))
            elif y[0]==0:
                d=sorted(a for a in v if u.get(a)!=v[a] and not a.startswith('gone')); 
                if d: e.append('STALE '+','.join(d[:4]))
            if y[0]==0: e+=['%s FAILS'%z for z in sorted(built) if z!=q and z in S['roots'] and run(t,z,S)=='FAILS' and run(C if 0 else t,z,S)=='FAILS']
            z=build(b,t+'/'+q)
            if y[0]==0 and z[2] not in('0','-'): e.append('NOT SETTLED '+z[2])
            lab.append((e,x[2]))
        wipe(C); res.append((lab,len(hist)))
        a,b=set(lab[0][0]),set(lab[1][0])
        c='WORSE' if b-a else 'BETTER' if a-b else 'BOTH' if a else 'ok'; tot[c]+=1
        if c=='WORSE':
            [wipe(t) for t in T]; return s,n,c,lab,hist
    [wipe(t) for t in T]; return s,n,' '.join(sorted(tot)),lab,hist
if __name__=='__main__':
    c=collections.Counter(); sh=collections.Counter()
    for s in range(int(sys.argv[3]),int(sys.argv[4])):
        s,n,k,lab,h=one(s); c['builds']+=n; c[k]+=1; key=(k,re.sub(r'[\w./,-]*/','',str(lab[1][0]))[:60]); sh[key]+=1
        if k=='WORSE' and (True or sh[key]<=int(os.environ.get('SHOW','1'))): print(s,k,'old',lab[0],'new',lab[1],'|',' ; '.join(h)[:600],flush=True)
    print(dict(c),'RTDONE')
