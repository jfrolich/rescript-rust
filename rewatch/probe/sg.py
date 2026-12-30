# sg.py BIN ROUNDS SEED [watch]: random edits before and DURING builds (types, values, syntax errors, older files, outputs removed, configuration, killed builds),
# then one build with nothing going on: exit code, errors, JavaScript, maps and warnings = a clean build; and the build after it compiles nothing.
import os,sys,random,subprocess,tempfile,time,signal,json,re,collections
B=os.path.abspath(sys.argv[1]); N=int(sys.argv[2]); SEED=int(sys.argv[3]); WATCH=len(sys.argv)>4; H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; ENV=dict(os.environ,NO_COLOR='1'); r=random.Random(SEED)
M=int(os.environ.get('M','60')); DUR=float(os.environ.get('DUR','0.15')); KILL=float(os.environ.get('KILL','0.25')); os.makedirs(H+'/w',exist_ok=True); T=tempfile.mkdtemp(prefix='s.',dir=H+'/w'); D=T+'/p'
def wipe(d):
    assert os.path.realpath(d).startswith(os.path.realpath(H)+'/w/'),d
    for a,ds,fs in os.walk(d,topdown=False):
        for f in fs: os.remove(a+'/'+f)
        for x in ds: os.remove(a+'/'+x) if os.path.islink(a+'/'+x) else os.rmdir(a+'/'+x)
    os.rmdir(d)
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
CF={'a':0,'p':0}; MAPS=SEED%2
def conf(p):
    c={'name':p,'sources':{'dir':'src','subdirs':True},'package-specs':{'module':'esmodule','in-source':bool(SEED%3)},'suffix':'.mjs','warnings':{'number':'-a+27+3'}}
    if CF[p]%2==0: c['compiler-flags']=['-bs-cross-module-opt']
    if CF[p]>=2: c['warnings']={'number':'-a+3'}
    if p=='p': c['dependencies']=['a']
    if MAPS and p=='p': c['sourceMap']={'enabled':'always','mode':'linked'}
    return json.dumps(c)
base=lambda p:'' if p=='p' else 'packages/a/'
X={}; names=[]
for p,k in (('a',M//3),('p',M)):
    for i in range(k):
        m='%s%d'%('A' if p=='a' else 'P',i); X[m]=dict(p=p,c=r.choice('is'),v=r.randint(1,99),ar=r.choice([1,2]),t=0,n=0,eff=0,warn=r.random()<.12,dep=r.random()<.08,intf=r.random()<.25,bad=0,syn=0,nl=0,ex=0,uses=[]); X[m]['c0']=X[m]['c']
        lo=names[-8:]+r.sample(names,min(3,len(names)))
        for d in r.sample(lo,min(len(lo),r.randint(1,3))) if lo else []: X[m]['uses'].append((d,r.choice(['c','c2','f','f','alias','incl','v','old']),X[d]['c'],X[d]['ar']))
        names.append(m)
def text(m):
    a=X[m]; o=['']*a['nl']
    for k,(d,how,c,ar) in enumerate(a['uses']):
        if how=='c': o.append('let u%d: %s = %s.c'%(k,{'i':'int','s':'string'}[c],d))
        elif how=='c2': o.append('let u%d = () => %s'%(k,'%s.c + 1'%d if c=='i' else '%s.c ++ "x"'%d))
        elif how=='f': o.append('let u%d = () => %s.f(%s)'%(k,d,'1' if ar==1 else '1, 2'))
        elif how=='v': o.append('let u%d = z => switch z { | %s.A => 1 | B(n) => n }'%(k,d))
        elif how=='alias': o.append('module R%d = %s\nlet u%d = R%d.c'%(k,d,k,k))
        elif how=='incl': o.append('module I%d = {include %s}\nlet u%d = I%d.c'%(k,d,k,k))
        elif how=='old': o.append('let u%d = () => %s.old'%(k,d))
    o.append('let c = %s'%(a['v'] if a['c']=='i' else '"s%d"'%a['v'])); o.append('let f = %s'%('p => p + %d'%a['n'] if a['ar']==1 else '(p, q) => p - q + %d'%a['n'])); o.append('type v = A | B(int)')
    o.append(('@deprecated("no %d") '%a['n'] if a['dep'] else '')+'let old = 1')
    if a['warn']: o.append('let g = () => { let unused = %d\n 2 }'%a['v'])
    if a['ex']: o.append('let extra = %d'%a['n'])
    if a['eff']: o.append('Console.log("%s")'%m)
    if a['bad']: o.append('let w: int = "no"')
    if a['syn']: o.append('let = (')
    return '\n'.join(o)+'\n'
def itext(m): a=X[m]; return '\n'*a['nl']+'let c: %s\nlet f: %s\ntype v = A | B(int)\n%slet old: int\n'%({'i':'int','s':'string'}[a['c']],'int => int' if a['ar']==1 else '(int, int) => int','@deprecated("no") ' if a['dep'] else '')
def src(m): return base(X[m]['p'])+'src/%s.res'%m
def allf():
    F={'rescript.json':conf('p'),'packages/a/rescript.json':conf('a')}
    for m in X:
        F[src(m)]=text(m)
        if X[m]['intf']: F[src(m)+'i']=itext(m)
    return F
F={}
def put(older=False):
    G=allf()
    for f,t in G.items():
        if F.get(f)!=t:
            if older: w(T+'/tmp',t); q=time.time()-r.randint(5,10**6); os.utime(T+'/tmp',(q,q)); os.rename(T+'/tmp',D+'/'+f)
            else: w(D+'/'+f,t)
    F.clear(); F.update(G)
last=collections.deque(maxlen=6)
def edit():
    m=r.choice(names); a=X[m]; k=r.choice(['v','v','n','n','c','ar','undo','undo','undo','bad','syn','fix','fix','fix','eff','warn','dep','nl','ex','back','back','older','touch','rmout','cfg'] )
    snap=dict(a)
    if k=='v': a['v']+=1
    elif k=='n': a['n']+=1
    elif k=='c' and r.random()<.5: a['c']='s' if a['c']=='i' else 'i'
    elif k=='ar' and r.random()<.3: a['ar']=3-a['ar']
    elif k in('undo','fix'):
        for q in (names if r.random()<.5 else [m]): X[q].update(bad=0,syn=0,c=X[q]['c0'],ar=X[q].get('ar0',X[q]['ar']))
    elif k in('bad','syn'): a[k]=1
    elif k in('eff','warn','dep','ex'): a[k]=not a[k]
    elif k=='nl': a['nl']=(a['nl']+1)%4
    elif k=='back' and last: q,s=last[r.randrange(len(last))]; X[q].update(s) # an earlier text again
    elif k=='older': a['v']+=1; last.append((m,snap)); put(True); return 'older '+m
    elif k=='touch': os.utime(D+'/'+src(m)); return 'touch '+m
    elif k=='rmout':
        o=outs(D); z=r.choice(sorted(q for q in o if q.endswith('.mjs')) or [None])
        if z: os.remove(D+'/'+z)
        return 'rmout %s'%z
    elif k=='cfg' and r.random()<.5: q=r.choice('ap'); CF[q]=(CF[q]+1)%4; k+=q
    if k!='back': last.append((m,snap))
    put(); return k+' '+m
for m in X: X[m]['ar0']=X[m]['ar']
def outs(d):
    z={}
    for a,ds,fs in os.walk(d):
        ds[:]=[x for x in ds if x not in('node_modules','rescript')]
        for f in fs:
            if f.endswith(('.mjs','.map')):
                try: z[os.path.relpath(a+'/'+f,d)]=open(a+'/'+f).read()
                except FileNotFoundError: pass
    return z
def fresh(d):
    os.makedirs(d+'/node_modules/@rescript'); os.symlink(RT,d+'/node_modules/@rescript/runtime'); os.symlink('../packages/a',d+'/node_modules/a')
def build(d):
    p=subprocess.run([B,'build'],cwd=d,env=ENV,capture_output=True,text=True,errors='replace',timeout=120); t=p.stdout+p.stderr
    e=sorted(set(re.findall(r"(?:found a bug|yntax error)[^\n]*\n\s*\S*?(\w+\.resi?:\S+)",t))); q=sorted(re.findall(r"Warning number \d+[^\n]*\n\s*\S*?(\w+\.resi?:\S+)",t)); return p.returncode,e,q,t
fresh(D); put(); x=build(D); assert x[0]==0,x[3][-600:]; c=collections.Counter(); t0=time.time(); P=None
if WATCH:
    L=open(T+'/log','w'); P=subprocess.Popen([B,'watch'],cwd=D,stdout=L,stderr=L,env=ENV); txt=lambda:open(T+'/log',errors='replace').read()
    while 'Finished' not in txt(): time.sleep(.05)
    time.sleep(.8)
for g in range(N):
    h=[edit() for _ in range(r.randint(0 if not WATCH else 1,3))]; bad=[]
    if WATCH:
        for _ in range(r.randint(1,5)): time.sleep(r.random()*DUR); h.append(edit()); c['saves']+=1
        a=txt(); t=time.time(); e=t+40
        while time.time()-t<1.0 and time.time()<e:
            time.sleep(.04); b=txt()
            if a!=b: a=b; t=time.time()
        if P.poll() is not None: print(g,'WATCHER GONE',a[-500:]); c['bad']+=1; break
        if 'panicked' in a: bad.append('PANIC')
    else:
        for _ in range(r.randint(1,2)):
            k=subprocess.Popen([B,'build'],cwd=D,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); h.append('|')
            for _ in range(r.randint(1,4)): time.sleep(r.random()*DUR/2); c['during']+=k.poll() is None; c['saves']+=1; h.append(edit())
            if r.random()<KILL and k.poll() is None: k.kill(); h.append('KILLED'); c['killed']+=1
            q=[subprocess.Popen([B,'build','--check-only'],cwd=D,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL) for _ in range(2 if os.environ.get('CHECK') else 0)]
            if q: h.append('check'); time.sleep(r.random()*DUR/4); h.append(edit())
            [z.wait() for z in q]; k.wait()
            if r.random()<.3: h.append(edit())
    C=T+'/c%d'%g; fresh(C); [w(C+'/'+f,t) for f,t in F.items()]; y=build(C)
    if WATCH:
        # a removed output is no source event: only files a build writes are compared; errors by the last build of the log
        err=max(a.rfind('found a bug'),a.rfind('yntax error'),a.rfind("can't be found"),a.rfind('Build failed')); fin=a.rfind('Finished ')
        miss=[z.split(' ')[1] for z in h if z.startswith('rmout')]
        if y[0]==0:
            c['compared']+=1; u,v=outs(D),outs(C); d=[z for z in v if u.get(z)!=v[z] and not(z not in u)]
            if d: bad.append('STALE %s'%d[:4])
            if err>fin: bad.append('ERROR LEFT')
        elif err<fin: bad.append('MISSED ERROR %s'%y[1])
        if bad: x=build(D); bad.append('a build after it: %s'%('still stale' if [z for z in outs(C) if outs(D).get(z)!=outs(C)[z]] else 'right'))
        elif r.random()<.3 : build(D) if 0 else None
    else:
        x=build(D); u,v=outs(D),outs(C)
        if 'panicked' in x[3]+y[3]: bad.append('PANIC')
        if x[0]!=y[0]: bad.append('WRONG %s %s'%('ACCEPT' if x[0]==0 else 'REFUSAL',(x[1],y[1])))
        elif y[0]==0:
            c['compared']+=1; d=[z for z in set(u)|set(v) if u.get(z)!=v.get(z)]
            if d: bad.append('STALE %s'%d[:4])
            if x[2]!=y[2]: bad.append('WARNINGS %s | %s'%([z for z in x[2] if z not in y[2]][:3],[z for z in y[2] if z not in x[2]][:3]))
            z=build(D)[3]; n=re.findall(r'Compiled (\d+)',z)
            if n and n[0]!='0': bad.append('NOT SETTLED %s'%n)
        elif x[1]!=y[1]: bad.append('ERRORS %s | %s'%(x[1][:3],y[1][:3]))
    wipe(C)
    if bad:
        c['bad']+=1; c[bad[0].split()[0]]+=1; print(g,bad,h,flush=True)
        # begin the next round right
        [os.remove(D+'/'+z) for z in outs(D)]
        for f,t in F.items(): w(D+'/'+f,t+'\n' if f.endswith('.res') else t)
        time.sleep(.1); [w(D+'/'+f,t) for f,t in F.items()]
        if WATCH: time.sleep(2.5)
        else: build(D)
if P and P.poll() is None: P.send_signal(signal.SIGINT); P.wait(20)
print('SG','watch' if WATCH else 'build','seed',SEED,'rounds',N,dict(c),'%.0f s'%(time.time()-t0)); wipe(T)
