# dl.py BIN FROM TO: can builds wait for each other for ever? 3-5 projects over packages k0..k3 (any order, shared), hooks in projects that start build / check / clean /
# watch-free chains of ANOTHER project, each hook acts ONCE (mkdir), depth <= 3, all started together, one of them may be a watcher. Limit 1 s. Judged: every process ends in
# WAIT s; no build outside a hook gives up; none fails unless a command inside failed; afterwards (hooks quiet) every root equals the text of the last save.
import os,sys,json,random,subprocess,tempfile,time,re,collections,signal
from par import w
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; B=os.path.abspath(sys.argv[1]); WAIT=float(os.environ.get('WAIT','45'))
ENV=dict(os.environ,NO_COLOR='1',RESCRIPT_TEST_LOCK_LIMIT_SECONDS=os.environ.get('LIM','1')); C=collections.Counter()
rd=lambda p:open(p,errors='replace').read() if os.path.exists(p) else ''
def wipe(T):
    assert T.startswith(H+'/w/')
    for a,ds,fs in os.walk(T,topdown=False):
        l=[d for d in ds if os.path.islink(a+'/'+d)]
        for f in fs+l: os.remove(a+'/'+f)
        for d in ds:
            if d not in l: os.rmdir(a+'/'+d)
    os.rmdir(T)
HOOK='''[ -e "$T/quiet" ] && exit 0
n=$1; shift
mkdir "$T/did.$n" 2>/dev/null || exit 0
[ "${RV_DEPTH:-0}" -lt 3 ] || exit 0
export RV_DEPTH=$((${RV_DEPTH:-0}+1))
i=0; while [ $i -lt 8 ] && [ ! -e "$T/did.$1" ]; do i=$((i+1)); sleep 0.05; done; shift
s=0; k=0
for c in "$@"; do k=$((k+1)); (eval "$c") > "$T/in.$n.$k" 2>&1; e=$?; echo "exit $e" >> "$T/in.$n.$k"; [ $e = 0 ] || s=$e; done
exit $s
'''
def one(seed):
    r=random.Random(seed); T=os.path.realpath(tempfile.mkdtemp(prefix='dl.%d.'%seed,dir=H+'/w')); w(T+'/hook.sh',HOOK); n=r.choice([3,3,4,5]); P=['a','b','c','d','e'][:n]; K=['k0','k1','k2','k3'][:r.choice([2,3,4])]
    use={p:r.sample(K,r.randint(1,min(3,len(K)))) for p in P}; hooks={}
    for k in K: w(T+'/%s/rescript.json'%k,json.dumps({'name':k,'sources':'src'})); w(T+'/%s/src/V%s.res'%(k,k),'let c = 1\n')
    for p in P:
        c={'name':p,'sources':'src','dependencies':use[p],'package-specs':{'module':'esmodule','in-source':True},'suffix':'.%s.mjs'%p}
        if r.random()<.8:
            acts=[]
            for _ in range(r.choice([1,1,2])):
                o=r.choice([x for x in P]); acts.append('cd $T/%s && '%o+r.choice(['$B build','$B build','$B build','$B clean','$B build --check-only','$B build --after-build \\"$B build $T/%s\\"'%r.choice(P)]))
            hooks[p]=acts; c['js-post-build']={'cmd':'sh $T/hook.sh %s %s %s'%(p,r.choice(P),' '.join("'%s'"%a for a in acts))}
        w(T+'/%s/rescript.json'%p,json.dumps(c)); w(T+'/%s/src/M%s.res'%(p,p),'let m = '+' + '.join('V%s.c'%k for k in use[p])+'\n'); nm=T+'/%s/node_modules'%p; os.makedirs(nm+'/@rescript'); os.symlink(RT,nm+'/@rescript/runtime'); [os.symlink(T+'/'+k,nm+'/'+k) for k in use[p]]
    env=dict(ENV,T=T,B=B); Q={}; bad=[]; wat=r.choice(P) if r.random()<.4 else None; order=P[:]; r.shuffle(order); t=time.time()
    for p in order+([r.choice(P)] if r.random()<.4 else []):
        k=p if p not in Q else p+'2'; Q[k]=subprocess.Popen([B,'watch' if k==wat else 'build'],cwd=T+'/'+p,env=env,stdout=open(T+'/o.'+k,'w'),stderr=subprocess.STDOUT,start_new_session=True); time.sleep(r.choice([0,0,.03,.15]))
    for k,q in Q.items():
        try:
            if k==wat:
                while not re.search('inished|ailed|Could not',rd(T+'/o.'+k)) and time.time()-t<WAIT: time.sleep(.03)
                if time.time()-t>=WAIT: bad.append('WATCHER NEVER BUILDS')
            else: q.wait(max(.1,WAIT-(time.time()-t)))
        except subprocess.TimeoutExpired: bad.append('FOR EVER '+k)
    el=time.time()-t; ins=''.join(rd(T+'/'+f) for f in sorted(os.listdir(T)) if f.startswith('in.')); failed=any(l.startswith('exit ') and l!='exit 0' for l in ins.split('\n'))
    C['gave up inside']+=ins.count('does not wait any longer'); C['refused inside']+=ins.count('which started this build'); C['long wait said']+=sum(rd(T+'/o.'+k).count('Still waiting') for k in Q); C['slowest']=max(C['slowest'],int(el))
    for k,q in Q.items():
        o=rd(T+'/o.'+k)
        if re.search('panicked|Could not record',o) or 'panicked' in ins: bad.append('PANIC '+k)
        if 'does not wait any longer' in re.sub(r'(?s)js-post-build command failed.*','',o): bad.append('OUTSIDE GAVE UP '+k)
        if k!=wat and q.returncode not in(0,None) and not failed: bad.append('EXIT %s %s'%(k,q.returncode)); 
    for q in Q.values():
        try: os.killpg(q.pid,signal.SIGTERM if not bad else signal.SIGKILL)
        except OSError: pass
        try: q.wait(5)
        except subprocess.TimeoutExpired: bad.append('SIGTERM IGNORED'); os.killpg(q.pid,signal.SIGKILL); q.wait()
    w(T+'/quiet','')
    if not bad:
        for k in K: w(T+'/%s/src/V%s.res'%(k,k),'let c = 77\n')
        for p in P:
            q=subprocess.run([B,'build'],cwd=T+'/'+p,env=env,capture_output=True,text=True,timeout=60)
            if q.returncode or any('c = 77' not in rd(T+'/%s/src/V%s.%s.mjs'%(k,k,p)) for k in use[p]) or not os.path.exists(T+'/%s/src/M%s.%s.mjs'%(p,p,p)): bad.append('AFTER %s %s'%(p,(q.stdout+q.stderr)[-200:]))
    if not bad: wipe(T)
    return bad,'%s watch %s %s'%(use,wat,hooks),T
t0=time.time()
for seed in range(int(sys.argv[2]),int(sys.argv[3])):
    if time.time()-t0>float(os.environ.get('MAX','300')): print('stopped at',seed); break
    bad,h,T=one(seed); C['bad' if bad else 'ok']+=1
    if bad: print(seed,bad,'|',h,'|',os.path.basename(T),flush=True)
print(os.path.basename(B),dict(C),'DLDONE')
