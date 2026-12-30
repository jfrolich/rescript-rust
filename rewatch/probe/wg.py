# wg.py BIN FROM TO: a watcher over random folder and file actions (some during a build); after each group, once it is quiet:
# outputs = a clean build of the same sources, and no build goes on without an action. No extra edit is made, so a missed event shows.
import os,sys,random,subprocess,time,signal,tempfile,collections,re,json
B=os.path.abspath(sys.argv[1]); H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; ENV=dict(os.environ,NO_COLOR='1')
QUIET=float(os.environ.get('QUIET','0.9'))
def wipe(d):
    assert os.path.realpath(d).startswith(os.path.realpath(H)+'/w/'),d
    for r,ds,fs in os.walk(d,topdown=False):
        for f in fs: os.remove(r+'/'+f)
        for x in ds: os.remove(r+'/'+x) if os.path.islink(r+'/'+x) else os.rmdir(r+'/'+x)
    os.rmdir(d)
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def srcs(d): return {os.path.relpath(r+'/'+f,d):open(r+'/'+f).read() for r,ds,fs in os.walk(d) if '/lib' not in r[len(d):] and 'node_modules' not in r[len(d):] for f in fs if f.endswith(('.res','.resi'))}
def dirs(d): return [os.path.relpath(r,d) for r,ds,fs in os.walk(d) if '/lib' not in r[len(d):]+'/' and 'node_modules' not in r[len(d):]]
def outs(d,ins): return {os.path.relpath(r+'/'+f,d):open(r+'/'+f).read() for r,ds,fs in os.walk(d) if 'node_modules' not in r[len(d):] and '/lib/rescript' not in r for f in fs if f.endswith('.mjs')}
def one(s):
    r=random.Random(s); T=tempfile.mkdtemp(prefix='%d.'%s,dir=H+'/w'); D=T+'/p'; O=T+'/o'; os.makedirs(O); ins=r.random()<.5; S=[{'dir':'src','subdirs':True}]
    k=r.random()
    if k<.3: S.append('flat')
    elif k<.6: S.append(r.choice(['src/d0',{'dir':'src/d0','subdirs':True}]))
    elif k<.75: S=[{'dir':'.','subdirs':True}]
    elif k<.85: S=[{'dir':'./src/','subdirs':True},{'dir':'deep/er/src','subdirs':True}]
    LAY=None; P0=''; sl=[]
    if os.environ.get('LAY'):
        LAY=int(os.environ['LAY']) if os.environ['LAY'].isdigit() and int(os.environ['LAY'])<9 else s%5
        rec=r.random()<.7; q=lambda d:{'dir':d,'subdirs':True} if rec else d
        if LAY==0: P0='pkg/'; S=[{'dir':'src','subdirs':True},q('../shared/x/src')]
        if LAY==1: S=[{'dir':'src','subdirs':True},q('link/x/src')]; sl=[('link','real')]
        if LAY==2: S=[{'dir':'src','subdirs':True},q('src/d0/in/src')]
        if LAY==3: S=[{'dir':'src','subdirs':True},q('one/two/src'),q('one/other/src')]
        if LAY==4: P0='pkg/'; S=[{'dir':'src','subdirs':True},q('../pkg/deep/src'),q('../shared/src')]
    cfg=json.dumps({'name':'p','sources':S,'package-specs':{'module':'esmodule','in-source':ins},'suffix':'.mjs'})
    w(D+'/'+P0+'rescript.json',cfg); n=[0]; tops={0:['pkg/src','shared/x/src'],1:['src','real/x/src'],2:['src','src/d0/in/src'],3:['src','one/two/src','one/other/src'],4:['pkg/src','pkg/deep/src','shared/src']}[LAY] if LAY is not None else ['src']+(['flat'] if 'flat' in S else [])+(['deep/er/src'] if len(S)>1 and isinstance(S[1],dict) and S[1]['dir'][:4]=='deep' else [])
    def mod(d):
        n[0]+=1; ms=[os.path.basename(f)[:-4] for f in srcs(D) if f.endswith('.res') and not f.startswith('flat/x')]
        body='let v = %d\n'%n[0]
        if ms and r.random()<.3 and not P0: body='let v = %s.v\n'%r.choice(ms)
        w('%s/M%d.res'%(d,n[0]),body)
        if r.random()<.15: w('%s/M%d.resi'%(d,n[0]),'let v: int\n')
    for t in tops: os.makedirs(D+'/'+t,exist_ok=True); mod(D+'/'+t)
    for a,b in sl: os.symlink(b,D+'/'+a)
    mod(D+'/'+tops[0]+'/d0'); mod(D+'/'+tops[0]+'/d0/e')
    if not (len(S)==1): pass
    log=T+'/log'; L=open(log,'w'); P=subprocess.Popen([B,'watch'],cwd=D+'/'+P0,stdout=L,stderr=L,env=ENV); hist=[str(S)+(' in' if ins else ' out')]; bad=[]; steps=0; extra=[]; race=[]
    txt=lambda:open(log,errors='replace').read()
    def quiet(first=False):
        e=time.time()+(12 if first else 60); a=txt(); t=time.time(); 
        while time.time()<e:
            time.sleep(.05); b=txt()
            if b!=a: a=b; t=time.time()
            elif time.time()-t>QUIET and (not first or 'Finished' in b): return True
            if P.poll() is not None: return False
        return False
    def act():
        ds=[d for d in dirs(D) if any(d==t or d.startswith(t+'/') for t in tops)]; sub=[d for d in ds if d not in tops and d!='deep/er']; fs=[f for f in srcs(D) if not f.startswith('Beside') and '/Beside' not in f]
        k=r.choice(['fill','fill','two','in','in','out','ren','ren','del','again','save','save','new','rmf','empty','rmfill','up','link','top']+(['mid','mid','top','busy'] if LAY is not None else []))
        d=r.choice(ds) if ds else 'src'; q=D+'/'; n[0]+=1; N='n%d'%n[0]
        if k=='fill': mod(q+d+'/'+N)
        elif k=='two': mod(q+d+'/'+N+'/deep'); mod(q+d+'/'+N)
        elif k=='in':
            if os.listdir(O) and r.random()<.6: x=r.choice(sorted(os.listdir(O))); os.rename(O+'/'+x,q+d+'/'+N+x[:3])
            else: mod(O+'/t'+N+'/deep'); mod(O+'/t'+N); os.rename(O+'/t'+N,q+d+'/'+N)
        elif k=='out' and sub: d=r.choice(sub); os.rename(q+d,O+'/'+N)
        elif k=='ren' and sub:
            d=r.choice(sub); e=r.choice([x for x in ds if not (x+'/').startswith(d+'/')]); os.rename(q+d,q+e+'/'+N)
        elif k=='del' and sub: d=r.choice(sub); wipe(q+d)
        elif k=='again' and sub:
            d=r.choice(sub); wipe(q+d); 
            if r.random()<.5: time.sleep(r.random()*.03)
            mod(q+d)
        elif k=='save' and P0 and not [f for f in fs if f.startswith('pkg/src/') and f.endswith('.res')]: return
        elif k=='save' and fs: fs=[f for f in fs if not P0 or f.startswith('pkg/src/')]; f=r.choice([f for f in fs if f.endswith('.res')] or fs); d=f; open(q+f,'w').write('let v = %d\n'%n[0]) if f.endswith('.res') else None
        elif k=='new': mod(q+d)
        elif k=='rmf' and fs: d=r.choice(fs); os.remove(q+d)
        elif k=='empty': os.makedirs(q+d+'/'+N)
        elif k=='rmfill': os.makedirs(q+d+'/'+N); time.sleep(r.random()*.1); mod(q+d+'/'+N)
        elif k=='up' and sub: # a checkout: many folders at once
            for i in range(12): mod(q+d+'/%s_%d'%(N,i))
        elif k=='link' and os.environ.get('LINK'): mod(T+'/k/k'+N); os.symlink(T+'/k/k'+N,q+d+'/'+N)
        elif k=='top' and len(S)>0:
            t=r.choice([t for t in tops if os.path.isdir(q+t)] or ['.']);
            if t=='.': return
            os.rename(q+t,O+'/top'); time.sleep(r.random()*float(os.environ.get('GAP','0.3'))); os.rename(O+'/top',q+t); mod(q+t+'/'+N); d=t
        elif k=='mid' and [t for t in tops if t.count('/')>0+(P0!='' and t.startswith('pkg'))]: # a folder above a source folder goes and comes back
            t=r.choice([t for t in tops if t.count('/')>0+(P0!='' and t.startswith('pkg'))]).split('/'); lo=2 if P0 and t[0]=='pkg' else 1
            if LAY==2: lo=2
            if not os.path.isdir(q+'/'.join(t)): return
            t='/'.join(t[:r.randint(lo,max(lo,len(t)-1))] or t[:1]); os.rename(q+t,O+'/mid'); time.sleep(r.random()*float(os.environ.get('GAP','0.3'))); os.rename(O+'/mid',q+t)
            u=r.choice([x for x in tops if (x+'/').startswith(t+'/')] or [t]); mod(q+u); d=t
        elif k=='busy': # beside the sources: no build is asked for
            t=r.choice(tops); u=os.path.dirname(t) or '.'; os.path.isdir(q+u) and w(q+u+'/dist%s/x.js'%N,'1'); w(q+u+'/Beside%s.res'%N if u!='.' and not any(u==x or u.startswith(x+'/') for x in tops) else q+u+'/z.txt','let v = 1\n'); d=u
        else: return
        hist.append(k+' '+d)
    try:
        if not quiet(True): bad.append('NO FIRST BUILD')
        for g in range(r.randint(4,8)):
            if bad: break
            hist.append('|')
            for _ in range(r.choice([1,1,2,3])):
                try: act()
                except OSError as e: race.append(str(e)[:60]); break
                r.random()<.5 and time.sleep(r.random()*.12)
            if race: break
            z=txt().count('Finished ')
            if not quiet(): bad.append('NEVER QUIET' if P.poll() is None else 'WATCHER GONE'); break
            steps+=1; C=tempfile.mkdtemp(prefix='c.',dir=T)
            w(C+'/'+P0+'rescript.json',cfg); [os.makedirs(C+'/'+d,exist_ok=True) for d in dirs(D)]
            for f,t in srcs(D).items(): w(C+'/'+f,t)
            for d in dirs(D):
                if os.path.islink(D+'/'+d): pass
            for rr,ds,fs in os.walk(D):
                for x in ds:
                    if os.path.islink(rr+'/'+x) and 'node_modules' not in rr: os.symlink(os.readlink(rr+'/'+x),C+'/'+os.path.relpath(rr+'/'+x,D))
            c=subprocess.run([B,'build'],cwd=C+'/'+P0,env=ENV,capture_output=True,text=True,timeout=60); a=txt()
            err=max(a.rfind("can't be found"),a.rfind('found a bug'),a.rfind('Could not'),a.rfind('failed'),a.rfind('ircular'),a.rfind('uplicate')); fin=a.rfind('Finished ')
            if 'panicked' in a: bad.append('PANIC')
            if c.returncode==0:
                x,y=outs(D,ins),outs(C,ins)
                if x!=y and set(x)-set(y) and not set(y)-set(x) and all(x[k]==y[k] for k in y):
                    ex=sorted(set(x)-set(y)); hist.append('EXTRA'); extra.append((g,ex)); [os.remove(D+'/'+k) for k in ex] if ins else None
                    if ins: x=y
                if x!=y: bad.append('STALE '+str(([k for k in y if k not in x][:3],[k for k in x if k not in y][:3],[k for k in x if k in y and x[k]!=y[k]][:3])))
                elif err>fin: bad.append('ERROR LEFT')
            elif err<fin: bad.append('MISSED ERROR '+re.sub(r'\s+',' ',(c.stdout+c.stderr)[-160:]))
            wipe(C)
        if race: hist.append('RACE '+race[0])
    finally:
        P.send_signal(signal.SIGINT)
        try: P.wait(20)
        except Exception: P.kill(); bad.append('NO EXIT')
    if bad and os.environ.get('KEEP'): print('kept',T)
    else: wipe(T)
    return s,steps,bad,[str(LAY)]+hist+[str(extra)] if extra else [str(LAY)]+hist
if __name__=='__main__':
    os.makedirs(H+'/w',exist_ok=True); import concurrent.futures as cf; c=collections.Counter()
    with cf.ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for s,st,bad,h in ex.map(one,range(int(sys.argv[2]),int(sys.argv[3]))):
            c['steps']+=st; c['races']+='RACE' in ' '.join(h); c['in-source extras']+=h[-1].startswith('[(');  c['ok' if not bad else bad[0].split()[0]]+=1
            if bad: print(s,bad,' ; '.join(h)[-330:],flush=True)
    print(dict(c),'WGDONE')
