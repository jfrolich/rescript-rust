# w3.py BIN FROM TO: TWO WATCHERS on two roots that both see packages p and q (T and T/x; p, q in T/x), random edits in bursts at random gaps, now and then a build by
# hand of one root, a watcher killed (-9) and started again, a suffix of a root changed. After a burst each root's files must come to be those of a clean copy (20 s), and
# both watchers must then be silent. MAX seconds.
import os,sys,random,subprocess,tempfile,time,json,re,collections,signal
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; B=os.path.abspath(sys.argv[1]); LAY=[('esmodule','.mjs'),('commonjs','.cjs'),('esmodule','.res.js'),('commonjs','.js')]
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
class S:
    def __init__(s,r): s.r=r; s.m={}; s.n=0; s.sp={'p':0,'q':0}; a=r.choice(LAY); s.lay=[a,a if r.random()<.35 else r.choice([l for l in LAY if l!=a])]; s.own=[0,0]; [s.add(p) for p in 'pppqq']
    def add(s,p):
        k='%s%d'%(p.upper(),s.n); s.n+=1; s.m[k]=dict(p=p,v=0,ty=0,ref=[],d='src',i=0,e=0); s.reref(k); return k
    def reref(s,k): lo=[x for x in s.m if int(x[1:])<int(k[1:]) and (s.m[x]['p']=='p' or s.m[k]['p']=='q')]; s.m[k]['ref']=s.r.sample(lo,min(len(lo),s.r.randint(0,2)))
    def files(s):
        f={'x/p/rescript.json':json.dumps({'name':'p','sources':{'dir':'src','subdirs':True}})+' '*s.sp['p'],'x/q/rescript.json':json.dumps({'name':'q','sources':{'dir':'src','subdirs':True},'dependencies':['p']})+' '*s.sp['q'],'x/p/src/a/R':'','x/q/src/a/R':''}
        for k,a in s.m.items():
            b='x/%s/%s/%s'%(a['p'],a['d'],k); v='"s%d"'%a['v'] if a['ty'] else str(a['v'])
            f[b+'.res']=''.join('let u%d = %s.c\n'%(i,x) for i,x in enumerate(a['ref']) if x in s.m)+'let c = %s\n'%v+(['','let bad: int = "no"\n','let = (\n'][a['e']])
            if a['i']: f[b+'.resi']='let c: %s\n'%('string' if a['ty'] else 'int')
        for i,d in enumerate(('','x/')):
            f[d+'rescript.json']=json.dumps({'name':'r%d'%i,'sources':'src','dependencies':['p','q'],'package-specs':{'module':s.lay[i][0],'in-source':True},'suffix':s.lay[i][1]}); f[d+'src/Main%d.res'%i]='let o = %d\n'%s.own[i]+''.join('let u%d = %s.c\n'%(j,k) for j,k in enumerate(sorted(s.m)[:4]))
        return f
    def change(s):
        r=s.r; k=r.choice(sorted(s.m)); a=s.m[k]; o=r.choice(['v']*5+['ty']*3+['ref','add','del','mv','i','i','e','ok','ok','own','own','sp','lay'])
        if o=='v': a['v']+=1
        elif o=='ty': a['ty']^=1
        elif o=='ref': s.reref(k)
        elif o=='add': k=s.add(r.choice('pq'))
        elif o=='del':
            if len(s.m)<5: return
            del s.m[k]
        elif o=='mv': a['d']='src/a' if a['d']=='src' else 'src'
        elif o=='i': a['i']^=1
        elif o=='e': a['e']=r.choice([1,1,2])
        elif o=='ok': [z.update(e=0) for z in s.m.values()]
        elif o=='own': i=r.randrange(2); s.own[i]+=1; k=str(i)
        elif o=='sp':
            if r.random()<.6: return
            k=r.choice('pq'); s.sp[k]+=1
        elif o=='lay':
            if r.random()<.5: return
            i=r.randrange(2); s.lay[i]=r.choice(LAY); k='%d%s'%(i,s.lay[i][1])
        return o+' '+k
def sync(T,F,old):
    for f in old:
        if f not in F and os.path.exists(T+'/'+f): os.remove(T+'/'+f)
    for f,t in F.items():
        if old.get(f)!=t: w(T+'/'+f,t)
def links(T):
    for d,t in(('','x/'),('x/','')):
        n=T+'/'+d+'node_modules'; os.makedirs(n+'/@rescript'); os.symlink(RT,n+'/@rescript/runtime')
        for p in 'pq': os.symlink(T+'/x/'+p,n+'/'+p)
    for p in 'pq':
        n=T+'/x/'+p+'/node_modules'; os.makedirs(n+'/@rescript'); os.symlink(RT,n+'/@rescript/runtime')
    os.symlink(T+'/x/p',T+'/x/q/node_modules/p')
def disk(T,own,suf):
    z={}
    for a,ds,fs in os.walk(T):
        ds[:]=[x for x in ds if x not in('node_modules','lib')]
        for f in fs:
            q=os.path.relpath(a+'/'+f,T)
            if f.split('.',1)[-1]==suf[1:] and (q.startswith(own) or q.startswith(('x/p/','x/q/'))):
                try: z[q]=open(a+'/'+f).read()
                except OSError: pass
    return z
def wipe(T):
    if not T.startswith(H+'/w/'): return
    for a,ds,fs in os.walk(T,topdown=False):
        links=[d for d in ds if os.path.islink(a+'/'+d)]
        for f in fs+links: os.remove(a+'/'+f)
        for d in ds:
            if d not in links: os.rmdir(a+'/'+d)
    os.rmdir(T)
b=lambda T,d:subprocess.run([B,'build'],cwd=T+'/'+d,capture_output=True,text=True,timeout=90)
def one(seed):
    r=random.Random(seed); s=S(r); T=os.path.realpath(tempfile.mkdtemp(prefix='w3.%d.'%seed,dir=H+'/w')); F=s.files(); sync(T,F,{}); links(T); D=('','x/'); P=[None,None]; hist=[s.lay[0][1]+' '+s.lay[1][1]]; bad=[]; steps=0; builds=0
    def start(i): L=open(T+'/log%d'%i,'a'); P[i]=subprocess.Popen([B,'watch'],cwd=T+'/'+D[i],stdout=L,stderr=L)
    if r.random()<.5: b(T,D[r.randrange(2)]); hist.append('built')
    start(0); time.sleep(r.choice([0,0,.05,.5])); start(1); rd=lambda i:open(T+'/log%d'%i,errors='replace').read()
    t=time.time()
    while not all(re.search('inished|ailed',rd(i)) for i in(0,1)) and time.time()-t<30: time.sleep(.05)
    time.sleep(.6)
    for step in range(r.randint(4,8)):
        for _ in range(r.choice([1,1,2,3,5])):
            c=[x for x in (s.change() for _ in range(r.choice([1,1,2]))) if x]; G=s.files(); sync(T,G,F); F=G; hist.append('+'.join(c)); time.sleep(r.choice([0,0,.02,.05,.1,.3]))
            if r.random()<.12: i=r.randrange(2); hist.append('BUILD%d'%i); q=b(T,D[i]); 'panicked' in q.stdout+q.stderr and bad.append('PANIC')
            if r.random()<.05: i=r.randrange(2); P[i].kill(); P[i].wait(); hist.append('KILL%d'%i); start(i); time.sleep(r.choice([0,.3]))
        steps+=1; C=os.path.realpath(tempfile.mkdtemp(prefix='c3.',dir=H+'/w')); sync(C,F,{}); links(C); want=[]
        for i in(0,1):
            q=b(C,D[i]); want.append((q.returncode,disk(C,D[i]+'src/',s.lay[i][1]) if q.returncode==0 else None))
        if s.lay[0][1]==s.lay[1][1] and s.lay[0][0]!=s.lay[1][0]: want=[(9,None)]*2
        wipe(C); t=time.time(); left=None
        while time.time()-t<20:
            left=[(i,sorted(f for f in set(v)|set(g) if v.get(f)!=g.get(f))[:3]) for i,(c,v) in enumerate(want) if v is not None for g in [disk(T,D[i]+'src/',s.lay[i][1])] if g!=v]
            if not left: break
            time.sleep(.1)
        if left: bad.append('STALE %s'%left)
        for i in(0,1):
            if P[i].poll() is not None or 'panicked' in rd(i): bad.append('WATCHER %d GONE '%i+rd(i)[-300:])
        a=None; t=time.time()
        while time.time()-t<15:
            n=[len(rd(i)) for i in(0,1)]
            if n==a: break
            a=n; time.sleep(1.2)
        else: bad.append('NOT SILENT')
        if not left:
            again=[(i,f) for i,(c,v) in enumerate(want) if v is not None and disk(T,D[i]+'src/',s.lay[i][1])!=v for f in ['changed after it was right']]
            if again: bad.append('LATER %s'%again)
        if bad: break
    [ (p.terminate(),p.wait()) for p in P]
    if not bad and all(c==0 for c,_ in want):
        for i in(0,1,0):
            q=b(T,D[i])
            if disk(T,D[i]+'src/',s.lay[i][1])!=want[i][1]: bad.append('AFTER THE WATCHERS %d'%i)
    if any('Could not record' in rd(i) for i in(0,1)): bad.append('COULD NOT RECORD')
    if not bad: wipe(T)
    return seed,bad,steps,' ; '.join(hist),T
t=time.time(); C=collections.Counter()
for seed in range(int(sys.argv[2]),int(sys.argv[3])):
    if time.time()-t>float(os.environ.get('MAX','300')): print('stopped at',seed); break
    k,bad,st,h,T=one(seed); C['steps']+=st; C['bad' if bad else 'ok']+=1
    if bad: print(k,bad,'|',h,'|',T.split('/')[-1],flush=True)
print(os.path.basename(B),dict(C),'W3DONE')
