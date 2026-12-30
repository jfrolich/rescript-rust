# gw.py BIN FROM TO MODE: like gr.py, but MODE watch1: a watcher on one root, builds from another; watch2: watchers on two roots; con: both roots built at the same time.
# Once it is quiet each root's files = a clean build from it, and one more build of each root changes no file.
import os,sys,random,subprocess,tempfile,time,collections,signal
sys.argv,av=[sys.argv[0],sys.argv[1]],sys.argv
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import gr
from gr import W,sync,disk,build,wipe,LAY,H,ENV,B
MODE=av[4]
# r0 is the folder that holds everything, so that its watcher sees p and q; x/r1 is a project of its own in it
_files=W.files
W.files=lambda s:{(f[3:] if f.startswith('r0/') else f):t for f,t in _files(s).items()}
_nm=W.nm
W.nm=lambda s,T,d,deps:_nm(s,T,'.' if d=='r0' else d,deps)
at=lambda T,q:T if q=='r0' else T+'/'+q
def one(seed):
    s=W(seed); r=s.r; ks=r.sample(LAY,2); s.R={'r0':dict(lay=[ks[0]],sp=0,deps=['p','q'],alive=True,maps=False,on=None),'x/r1':dict(lay=[ks[1]],sp=0,deps=r.choice([['p'],['p','q']]),alive=True,maps=False,on=None)}
    T=tempfile.mkdtemp(prefix='gw%d.'%seed,dir=H+'/w'); F=s.files(); sync(T,F,{}); s.link(T); qs=['r0','x/r1']; hist=[str({d:(a['lay'],a['deps']) for d,a in s.R.items()})]; bad=[]; n=0; P={}
    if r.random()<.7: [build(at(T,q)) for q in r.sample(qs,r.choice([1,2]))]; hist.append('built first')
    def watch(q):
        L=open(T+'/log.'+q.replace('/','_'),'w'); P[q]=(subprocess.Popen([B,'watch'],cwd=at(T,q),stdout=L,stderr=L,env=ENV),L.name)
        t=time.time()
        while 'inished' not in open(L.name,errors='replace').read() and 'ailed' not in open(L.name,errors='replace').read() and time.time()-t<20: time.sleep(.03)
        time.sleep(.5)
    if MODE!='con': [watch(q) for q in (qs if MODE=='watch2' else qs[:1])]
    def quiet():
        z=lambda:[os.path.getsize(p[1]) for p in P.values()]; a=z(); t=e=time.time()
        while time.time()-t<.8 and time.time()-e<25:
            time.sleep(.04); b=z()
            if a!=b: a=b; t=time.time()
    for step in range(r.randint(4,8)):
        for _ in range(r.choice([1,1,2,3])):
            k=r.choice(['k','k','n','n','ty','ty','ref','add','del','ren','err','ok','ok','intf','sp','lay','pconf']); m=r.choice(sorted(s.X)); a=s.X[m]; q=r.choice(qs)
            if k in'kn': a[k]+=1
            elif k=='ty': a['ty']='s' if a['ty']=='i' else 'i'
            elif k=='ref': lo=[x for x in s.X if (x[0]=='P' or a['p']=='q') and not s.X[x]['dev'] and (x[0]!=m[0] or int(x[1:])<int(m[1:]))]; a['refs']=[(d,r.choice('ccffmi')) for d in r.sample(lo,min(len(lo),r.randint(0,2)))]
            elif k=='add': m=s.new(r.choice('pq'))
            elif k=='del':
                if len(s.X)<4: continue
                del s.X[m]
                for z in s.X.values(): z['refs']=[x for x in z['refs'] if x[0]!=m]
            elif k=='ren': a['dir']='src' if a['dir']!='src' else 'src/a'
            elif k=='err': a['err']=r.choice([1,1,2])
            elif k=='ok':
                for z in s.X.values(): z['err']=0; z['refs']=[(d,'c' if h=='n' and s.X.get(d,{}).get('ty')=='s' else h) for d,h in z['refs'] if d in s.X]
            elif k=='intf': a['intf']=not a['intf']
            elif k=='sp' : s.R[q]['sp']+=1; m=q
            elif k=='lay' and r.random()<.5:
                l=r.choice([z for z in LAY if z not in [s.R[d]['lay'][0] for d in qs]]); s.R[q]['lay']=[l]; m=q+l[2]
            elif k=='pconf' and r.random()<.4: m=r.choice('pq'); s.pc[m]+=1
            else: continue
            hist.append(k+' '+m)
        G=s.files(); sync(T,G,F); F=G; s.link(T); 
        if MODE=='con':
            hist.append('BOTH'); ps=[]
            for q in r.sample(qs,2): ps.append(subprocess.Popen([B,'build'],cwd=at(T,q),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)); time.sleep(r.choice([0,0,.003,.01]))
            for x in ps:
                o=x.communicate(timeout=60)[0]
                if 'panicked' in o or x.returncode<0 or 'Could not record' in o: bad.append('PANIC '+o[-300:])
        else:
            if MODE=='watch1' and r.random()<.7: time.sleep(r.choice([0,.02,.1,.4])); build(T+'/x/r1'); hist.append('BUILD x/r1')
            quiet()
            for q,(p,l) in P.items():
                if p.poll() is not None or 'panicked' in open(l,errors='replace').read(): bad.append('WATCHER GONE '+open(l,errors='replace').read()[-300:])
        n+=1; u=disk(T); vs={}
        for q in qs:
            C=tempfile.mkdtemp(prefix='c.',dir=H+'/w'); sync(C,F,{}); s.link(C); y=build(at(C,q)); vs[q]=(y,disk(C)); wipe(C)
        for q in (list(P) if MODE!='con' else qs):
            y,v=vs[q]
            if y[0]==0:
                d=[f for f in v if u.get(f)!=v[f]]
                if d and MODE!='con': bad.append('WATCH %s STALE %s'%(q,d[:4]))
        for q in qs+qs[:1]: # one build each, by hand
            if q in P: continue
            x=build(at(T,q)); y,v=vs[q]; u=disk(T)
            if x[0]!=y[0]: bad.append('EXIT %s %d clean %d'%(q,x[0],y[0]))
            elif y[0]==0:
                d=[f for f in v if u.get(f)!=v[f]]
                if d: bad.append('STALE %s %s'%(q,d[:4]))
        quiet(); u=disk(T)
        if all(y[0]==0 for y,_ in vs.values()):
            al=set(vs['r0'][1])|set(vs['x/r1'][1]); o=[f for f in u if f not in al]; l=[f for f in al if f not in u]
            if o: bad.append('ORPHAN %s'%o[:4])
            if l: bad.append('LOST %s'%l[:4])
        if bad: break
    for p,_ in P.values(): p.send_signal(signal.SIGINT)
    for p,_ in P.values(): p.wait(20)
    if bad and os.environ.get('KEEP'): hist.append(T)
    else: wipe(T)
    return n,bad,hist
c=collections.Counter(); t0=time.time()
for sd in range(int(av[2]),int(av[3])):
    n,b,h=one(sd); c['steps']+=n; k=' '.join(b[0].split()[:1]) if b else 'ok'; c[k]+=1
    if b and c[k]<=int(os.environ.get('SHOW','3')): print(sd,b,'|',' ; '.join(h)[-600:],flush=True)
    if time.time()-t0>float(os.environ.get('MAX','100')): print('stopped at',sd); break
print(MODE,dict(c),'GWDONE')
