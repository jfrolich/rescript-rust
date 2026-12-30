# gr.py BIN FROM TO: random sequences of two to four roots over packages p and q, with edits, renames, deletes, failed and killed builds.
# After EVERY build from root R: exit code and R's files = a clean build; the files of every other root are as its last build left them;
# no file is there that no root (living or gone) gives; a second build compiles nothing.
import os,sys,json,random,subprocess,tempfile,time,collections,shutil,re
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; ENV=dict(os.environ,NO_COLOR='1'); os.makedirs(H+'/w',exist_ok=True); B=os.path.abspath(sys.argv[1])
TWICE=os.environ.get('TWICE'); LINK=os.environ.get('LINK'); NOKILL=os.environ.get('NOKILL')
LAY=[('esmodule',True,'.mjs'),('commonjs',True,'.cjs'),('esmodule',False,'.mjs'),('commonjs',False,'.js'),('esmodule',True,'.res.js'),('esmodule',False,'.js')]
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def wipe(d):
    assert os.path.realpath(d).startswith(os.path.realpath(H)+'/w/')
    for a,ds,fs in os.walk(d,topdown=False):
        for f in fs: os.remove(a+'/'+f)
        for x in ds: os.remove(a+'/'+x) if os.path.islink(a+'/'+x) else os.rmdir(a+'/'+x)
    os.rmdir(d)
def outrel(lay,src):
    m,ins,suf=lay; b=re.sub(r'\.res$',suf,src); return b if ins else 'lib/%s/'%('es6' if m=='esmodule' else 'js')+b
def text(m,a):
    o=[]
    for i,(d,how) in enumerate(a['refs']):
        o.append({'c':'let u%d = %s.c','f':'let u%d = () => %s.f(1)','m':'module M%d = %s','i':'module I%d = {include %s}','n':'let u%d = %s.c + 1'}[how]%(i,d))
    o.append('let c = %s'%(a['k'] if a['ty']=='i' else '"s%d"'%a['k'])); o.append('let f = x => x + %d'%a['n'])
    if a['err']==1: o.append('let z: int = "no"')
    if a['err']==2: o.append('let = (')
    return '\n'.join(o)+'\n'
class W:
    def __init__(s,seed):
        r=s.r=random.Random(seed); s.X={}; s.R={}; s.pc={'p':0,'q':0}; s.F={}; s.old={}
        n=r.choice([2,2,3,3,4]); same=r.random()<.25; ks=[r.choice(LAY)]*4 if same else r.sample(LAY,4)
        dirs=['r0','x/r1','r2','p/in/r3']
        if r.random()<.3: dirs[1]='p'
        for i in range(n):
            d=dirs[i]; s.R[d]=dict(lay=[ks[i]]+([z for z in [r.choice(LAY)] if z!=ks[i]] if r.random()<.2 and d!='p' else []),sp=0,deps=['p','q'] if r.random()<.75 else ['p'],alive=True,maps=False,on=None)
            if d=='p': s.R[d]['deps']=['p']
        if 'r2' in s.R and r.random()<.3: s.R['r2']['deps'].append('r0'); s.R['r2']['deps']=sorted(set(s.R['r2']['deps'])|set(s.R['r0']['deps']))
        for i in range(r.randint(3,6)): s.new('p')
        for i in range(r.randint(2,4)): s.new('q')
        s.cnt=10
    def new(s,p,name=None):
        r=s.r; k=len(s.X); m=name or '%s%d'%(p.upper(),max([int(x[1:]) for x in s.X if x[0]==p.upper()]+[-1])+1)
        lo=[x for x in s.X if (x[0]=='P' or p=='q') and not s.X[x]['dev'] and (x[0]!=p.upper() or int(x[1:])<int(m[1:]))]
        s.X[m]=dict(p=p,k=r.randint(1,9),n=1,ty='i',err=0,dir=r.choice(['src','src/a']),dev=p=='p' and r.random()<.15,intf=r.random()<.2,refs=[(d,r.choice('ccffmin')) for d in r.sample(lo,min(len(lo),r.randint(0,2)))])
        return m
    def src(s,m): a=s.X[m]; return ('dev' if a['dev'] else a['dir'])+'/%s.res'%m
    def files(s):
        F={'p/dev/README':'x','p/src/README':'x','q/src/README':'x'}
        for p in 'pq':
            if p=='p' and 'p' in s.R: continue
            F[p+'/rescript.json']=s.pconf(p)
        for d,a in s.R.items():
            if a['alive']: F[d+'/rescript.json']=s.pconf('p',a) if d=='p' else s.rconf(d,a); 
            if a['alive'] and d!='p':
                up=[m for m in sorted(s.X) if not s.X[m]['dev'] and s.X[m]['p'] in a['deps']][:4]; n=os.path.basename(d).upper()
                F[d+'/src/%s.res'%n]=''.join('let v%d = %s.f(1)\n'%(i,m) for i,m in enumerate(up))
        for m,a in s.X.items():
            F[a['p']+'/'+s.src(m)]=text(m,a)
            if a['intf']: F[a['p']+'/'+s.src(m)+'i']='let c: %s\nlet f: int => int\n'%('int' if a['ty']=='i' else 'string')
        return F
    def specs(s,a):
        z={}; [z.setdefault(l[2],l) for l in a['lay']]; a['lay']=list(z.values()); return [{'module':m,'in-source':i,'suffix':x} for m,i,x in a['lay']]
    def pconf(s,p,a=None):
        c={'name':p,'sources':[{'dir':'src','subdirs':True}]+([{'dir':'dev','type':'dev'}] if p=='p' else [])}
        if p=='q': c['dependencies']=['p']
        if s.pc[p]%2: c['compiler-flags']=['-bs-cross-module-opt']
        if a: c['package-specs']=s.specs(a)
        return json.dumps(c)+' '*(s.pc[p]//2)
    def rconf(s,d,a):
        c={'name':os.path.basename(d),'sources':'src','dependencies':a['deps'],'package-specs':s.specs(a)}
        if a['maps']: c['sourceMap']={'enabled':'always','mode':'linked'}
        return json.dumps(c)+' '*a['sp']
    def link(s,T):
        for d,a in list(s.R.items()):
            if not a['alive'] : continue
            s.nm(T,d,a['deps'])
        s.nm(T,'q',['p']); s.nm(T,'p',[])
    def nm(s,T,d,deps):
        n=T+'/'+d+'/node_modules'; os.makedirs(n+'/@rescript',exist_ok=True)
        if not os.path.islink(n+'/@rescript/runtime'): os.symlink(RT,n+'/@rescript/runtime')
        for x in deps:
            if x!=d and not os.path.islink(n+'/'+x): os.symlink(os.path.relpath(T+'/'+x,n),n+'/'+x)
def sync(T,F,old):
    for f in old:
        if f not in F and os.path.exists(T+'/'+f): os.remove(T+'/'+f)
    for f,t in F.items():
        if old.get(f)!=t: w(T+'/'+f,t)
def disk(T):
    z={}
    for a,ds,fs in os.walk(T):
        ds[:]=[x for x in ds if x not in('node_modules','rescript') and not os.path.islink(a+'/'+x)]
        for f in fs:
            if f.endswith(('js','.map')): z[os.path.relpath(a+'/'+f,T)]=open(a+'/'+f).read()
    return z
def build(cwd,arg=()):
    p=subprocess.run([B,'build',*arg],cwd=cwd,env=ENV,capture_output=True,text=True,timeout=60); o=p.stdout+p.stderr; m=re.findall(r'Compiled (\d+)',o); return p.returncode,'panicked' in o or p.returncode<0,(m or ['0'])[0],o
def one(seed):
    s=W(seed); r=s.r; T=tempfile.mkdtemp(prefix='g%d.'%seed,dir=H+'/w'); os.symlink('.',T+'/lnk'); F=s.files(); sync(T,F,{}); s.link(T)
    hist=[' '.join('%s:%s%s'%(d,''.join(x[2]+('' if x[1] else '(lib)') for x in a['lay']),a['deps']) for d,a in s.R.items())]; snap={}; layout={}; former={'p':set(),'q':set()}; tainted=set(); bad=[]; nb=0; brok=None; gone={}
    readd=set()
    def srcs(p): return [s.src(m) for m in s.X if s.X[m]['p']==p]
    def drop(p,src):
        for R in snap.values():
            for l in LAY:
                for e in('','.map'): R.pop(p+'/'+outrel(l,src)+e,None)
    for step in range(r.randint(6,16)):
        for _ in range(r.choice([0,1,1,2,3]) if step else 0):
            k=r.choice(['k','k','k','n','ty','ty','ref','add','del','ren','err','err','ok','ok','ok','intf','pconf','sp','sp','lay','lay','maps','away','back','brk','touch','dep'])
            m=r.choice(sorted(s.X)); a=s.X[m]; q=r.choice([d for d in s.R]); A=s.R[q]
            if k in'kn': a[k]+=1
            elif k=='ty': a['ty']='s' if a['ty']=='i' else 'i'
            elif k=='ref':
                lo=[x for x in s.X if (x[0]=='P' or a['p']=='q') and not s.X[x]['dev'] and (x[0]!=m[0] or int(x[1:])<int(m[1:]))]; a['refs']=[(d,r.choice('ccffmi')) for d in r.sample(lo,min(len(lo),r.randint(0,2)))]
            elif k=='add': m=s.new(r.choice('pq'))
            elif k=='del':
                if any(d==m for z in s.X.values() for d,_ in z['refs']) and r.random()<.7: continue
                drop(a['p'],s.src(m)); del s.X[m]
                for z in s.X.values(): z['refs']=[x for x in z['refs'] if x[0]!=m] if r.random()<.8 else z['refs']
                if not s.X: s.new('p')
            elif k=='ren': drop(a['p'],s.src(m)); a['dir']='src' if a['dir']!='src' else 'src/a'
            elif k=='err': a['err']=r.choice([1,1,2])
            elif k=='ok':
                for z in s.X.values(): z['err']=0; z['refs']=[(d,'c' if h=='n' and s.X.get(d,{}).get('ty')=='s' else h) for d,h in z['refs'] if d in s.X]
            elif k=='intf': a['intf']=not a['intf']
            elif k=='pconf': m=r.choice('pq'); s.pc[m]+=1; q=m
            elif k=='sp': A['sp']+=1
            elif k=='lay': A['lay']=[r.choice(LAY)]
            elif k=='maps': A['maps']=not A['maps']
            elif k=='away' and q!='p' and A['alive'] and sum(z['alive'] for z in s.R.values())>1 and brok!=q:
                if any(q in z['deps'] for z in s.R.values()): continue
                A['alive']=False; os.makedirs(T+'/gone',exist_ok=True); g='gone/%d'%len(gone); gone[q]=(g,{f:t for f,t in F.items() if f.startswith(q+'/')}); os.rename(T+'/'+q,T+'/'+g); F={f:t for f,t in F.items() if not f.startswith(q+'/')}
            elif k=='back' and [d for d in s.R if not s.R[d]['alive']]:
                q=r.choice([d for d in s.R if not s.R[d]['alive']]); s.R[q]['alive']=True; g,fs=gone.pop(q); gone['x%d'%step+q]=('',{}); os.makedirs(os.path.dirname(T+'/'+q),exist_ok=True); os.rename(T+'/'+g,T+'/'+q); F.update(fs)
            elif k=='brk' and q!='p' and A['alive'] and brok is None: brok=q
            elif k=='touch' and A['alive']: os.utime(T+'/'+q+'/rescript.json')
            else: continue
            hist.append(k+' '+(q if k in('sp','lay','maps','away','back','brk','touch','pconf') else m)+(':%s'%s.R[q]['lay'][0][2] if k=='lay' else ''))
        G=s.files(); sync(T,G,F); F=G; s.link(T); live=[d for d in s.R if s.R[d]['alive']]
        if brok:
            # another root's configuration is half written while a root is built
            f=T+'/'+brok+'/rescript.json'; st=os.stat(f); t0=open(f).read(); open(f,'w').write(t0[:len(t0)//2]); live2=[d for d in live if d!=brok and brok not in s.R[d]['deps']]
            if live2: live=live2
            else: open(f,'w').write(t0); os.utime(f,ns=(st.st_atime_ns,st.st_mtime_ns)); brok=None
        q=r.choice(live); A=s.R[q]; cwd=T+'/'+q; arg=()
        if LINK and r.random()<.4: cwd,arg=(T+'/lnk/'+q,()) if r.random()<.5 else (T,('lnk/'+q,))
        pk=[p for p in 'pq' if p in A['deps']]
        if not NOKILL and r.random()<.12:
            k=subprocess.Popen([B,'build'],cwd=cwd if not arg else T+'/'+q,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); time.sleep(r.random()*.05); 
            if k.poll() is None: k.kill(); hist.append('KILL '+q); [tainted.add(outrel(l,x)[-7:]) for l in A['lay'] for x in ()]; tainted.update((p,)+l for p in pk for l in A['lay']); snap.pop(q,None)
            k.wait()
        if r.random()<.1: subprocess.run([B,'build','--check-only'],cwd=T+'/'+q,env=ENV,capture_output=True); hist.append('check '+q)
        hist.append('BUILD '+q+(' via link' if cwd!=T+'/'+q else '')); nb+=1
        C=tempfile.mkdtemp(prefix='c.',dir=H+'/w'); G2=dict(F); sync(C,G2,{}); s.link(C); y=build(C+'/'+q); v=disk(C); wipe(C)
        tw=[subprocess.Popen([B,'build'],cwd=T+'/'+q,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) for _ in range(r.choice([1,1,2]))] if TWICE else []
        x=build(cwd,arg)
        for k in tw:
            o=k.communicate(timeout=90)[0]
            if 'panicked' in o or k.returncode!=x[0] or 'Could not record' in o: bad.append('TWIN %s %s'%(k.returncode,o[-200:]))
        u=disk(T)
        if brok:
            f=T+'/'+brok+'/rescript.json'; open(f,'w').write(t0); hist[-1]+=' (%s broken)'%brok; brok=None
        if x[1]: bad.append('PANIC '+x[3][-200:])
        if x[0]!=y[0]: bad.append('EXIT %d clean %d: %s'%(x[0],y[0],(x[3]+y[3])[-300:]))
        mine={f:t for f,t in v.items()}
        parsestop=any(z['err']==2 for z in s.X.values() if z['p'] in pk)
        for p in pk:
            for d in s.R:
                if not s.R[d]['alive'] and (d,p) in layout and not parsestop: former[p]|=layout.pop((d,p))
            L=set(A['lay']); layout[(q,p)]=L|(layout.get((q,p),set()) if parsestop else set())
        if y[0]==0:
            shared={p+'/'+outrel(l,x)+e for (d2,p),v2 in layout.items() if d2!=q and (s.R[d2]['lay']!=A['lay'] or s.R[d2]['maps']!=A['maps']) for l in v2 for x in srcs(p) for e in ('','.map')}|({f for f in mine if f.startswith('r0/')} if q!='r0' else set())|({f for f in mine if f.startswith('r0/')} if 'r2' in s.R and 'r0' in s.R['r2']['deps'] else set())
            d=[f for f in mine if u.get(f)!=mine[f] and not (f in shared and f in u) and not (f in shared and f.endswith('.map'))]
            if d: bad.append('STALE '+' '.join(d[:4]))
            for R in snap.values():
                for f in list(R):
                    if f in mine: R[f]=u.get(f,'')
                    elif f.endswith('.map') and f[:-4] in mine: del R[f]
            snap[q]={f:u.get(f,'') for f,t in mine.items() if f.split('/')[0] in 'pq' and not f.startswith('p/in/')}
        else:
            # what a failed build wrote for files that others share
            sh={p+'/'+outrel(l,x)+e for p in pk for l in A['lay'] for x in srcs(p) for e in ('','.map')}
            for d,R in snap.items():
                for f in list(R):
                    if f in sh: del R[f]
            snap.pop(q,None)
        for d,R in snap.items():
            if d==q: continue
            m1=[f for f in R if f not in u]; c1=[f for f in R if f in u and u[f]!=R[f]]
            if m1: bad.append("LOST %s's %s"%(d,' '.join(m1[:3])))
            if c1: bad.append("CHANGED %s's %s"%(d,' '.join(c1[:3])))
        for p in pk:
            ok={p+'/'+outrel(l,x)+e for l in set().union(former[p],*(v2 for (d,pp),v2 in layout.items() if pp==p),{t[1:] for t in tainted if t[0]==p}) for x in srcs(p) for e in('','.map')}
            o=[f for f in u if f.startswith(p+'/') and not f.startswith('p/in/') and f not in ok]
            if o and not parsestop: bad.append('ORPHAN '+' '.join(o[:4]))
        if y[0]==0 and not bad:
            z=build(cwd,arg)
            if z[2]!='0': bad.append('NOT SETTLED '+z[2])
        if bad: break
    if not (bad and os.environ.get('KEEP')): wipe(T)
    else: hist.append(T)
    return seed,nb,bad,hist
if __name__=='__main__':
    c=collections.Counter(); t0=time.time(); show=int(os.environ.get('SHOW','6'))
    for sd in range(int(sys.argv[2]),int(sys.argv[3])):
        _,n,b,h=one(sd); c['builds']+=n; k=b[0].split()[0] if b else 'ok'; c[k]+=1
        if b and c[k]<=show: print(sd,b,'|',' ; '.join(h)[-700:],flush=True)
        if time.time()-t0>float(os.environ.get('MAX','100')): print('stopped at',sd); break
    print(dict(c),'GRDONE')
