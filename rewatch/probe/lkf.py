# lkf.py BIN...: single questions about the locks. No hook here starts a build except in (h), once, by a marker folder and with a depth counter.
import os,sys,subprocess,json,time,tempfile,re,signal,fcntl
from par import w
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; Q=os.environ.get('Q','abcdefgh'); LONG=os.environ.get('LONG')
def mk(hook=None,roots='ab',hookin='a'):
    T=os.path.realpath(tempfile.mkdtemp(prefix='lkf.',dir=H+'/w'))
    for p in 'pq': w(T+'/%s/rescript.json'%p,json.dumps({'name':p,'sources':'src'})); w(T+'/%s/src/%s.res'%(p,p.upper()),'let c = 1\n')
    for r in roots:
        c={'name':r,'sources':'src','dependencies':['p','q'],'package-specs':{'module':'esmodule','in-source':True},'suffix':'.%s.mjs'%r}
        if hook and r==hookin: c['js-post-build']={'cmd':hook(T)}
        w(T+'/%s/rescript.json'%r,json.dumps(c)); w(T+'/%s/src/M%s.res'%(r,r),'let m = P.c + Q.c\n'); os.makedirs(T+'/%s/node_modules/@rescript'%r); os.symlink(RT,T+'/%s/node_modules/@rescript/runtime'%r); [os.symlink(T+'/'+p,T+'/%s/node_modules/%s'%(r,p)) for p in 'pq']
    return T
rd=lambda p:open(p,errors='replace').read() if os.path.exists(p) else ''
def run(B,T,r,*a,t=90,env={}): s=time.time(); q=subprocess.run([B,*(a or ('build',))],cwd=T+'/'+r,capture_output=True,text=True,timeout=t,env={**os.environ,**env}); o=q.stdout+q.stderr; return q.returncode,round(time.time()-s,2),(re.findall(r'Compiled (\d+)',o) or ['-'])[0],re.findall(r'[^\n]*(?:Waiting|is building|Could not|already running|Another)[^\n]*',o)[:3]
def until(c,t=20):
    s=time.time()
    while not c() and time.time()-s<t: time.sleep(.01)
    return c()
for B in map(os.path.abspath,sys.argv[1:]):
    print('##',os.path.basename(B),flush=True)
    if 'a' in Q: # a guard that names a dead process, a live one that is not the holder, or half an id, and is free
        T=mk(); run(B,T,'a'); g=T+'/p/lib/rescript/.package.lock.guard'
        for x in('99999','%d'%os.getppid(),'','12','abc','4294967295999'): open(g,'w').write(x); print(' a guard %-14r'%x,run(B,T,'b'),repr(rd(g))[:16],flush=True)
        # held by a process that is not a build; its id is another's
        f=open(g,'r+'); fcntl.flock(f,fcntl.LOCK_EX); f.seek(0); f.truncate(); f.write('1'); f.flush()
        p=subprocess.Popen([B,'build'],cwd=T+'/a',stdout=open(T+'/o','w'),stderr=subprocess.STDOUT); until(lambda:'Waiting' in rd(T+'/o')); qf=open(T+'/q/lib/rescript/.package.lock.guard')
        try: fcntl.flock(qf,fcntl.LOCK_EX|fcntl.LOCK_NB); free=True; fcntl.flock(qf,fcntl.LOCK_UN)
        except OSError: free=False
        qf.close(); time.sleep(.3); f.close(); p.wait(30); print(' a held by a stranger: q free meanwhile',free,'exit',p.returncode,rd(T+'/o').split('\n')[:2],flush=True)
    if 'b' in Q: # a program that a WATCHER's js-post-build left running builds the same package while the watcher builds: refused, waits, or builds?
        T=mk(lambda T:'mkdir %s/once 2>/dev/null && (sh %s/left.sh > /dev/null 2>&1 &) ; [ -e %s/hold ] && mkdir %s/held 2>/dev/null && sleep 3; true'%(T,T,T,T))
        w(T+'/left.sh','while [ ! -e %s/held ]; do sleep 0.05; done\ncd %s/b && %s build > %s/left.log 2>&1; echo "exit $?" >> %s/left.log\nsleep 4\n%s build > %s/left2.log 2>&1; echo "exit $?" >> %s/left2.log\n'%(T,T,B,T,T,B,T,T))
        L=open(T+'/log','w'); p=subprocess.Popen([B,'watch'],cwd=T+'/a',stdout=L,stderr=L); until(lambda:'inished' in rd(T+'/log')); time.sleep(.7); w(T+'/hold',''); w(T+'/a/src/Ma.res','let m = P.c + Q.c + 1\n'); until(lambda:'exit' in rd(T+'/left2.log'),25)
        print(' b while the watcher builds:',rd(T+'/left.log')[-330:].replace('\n',' ; '),'| later:',rd(T+'/left2.log')[-60:].replace('\n',' ; '),flush=True); p.terminate(); p.wait()
    if 'c' in Q and LONG: # a holder that WORKS for more than 60 s
        T=mk(lambda T:'mkdir %s/held 2>/dev/null && sleep 66; true'%T); p=subprocess.Popen([B,'build'],cwd=T+'/a',stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); until(lambda:os.path.isdir(T+'/held')); q=run(B,T,'b',t=150); p.wait(120); print(' c holder works 66 s: b',q,'| a exit',p.returncode,flush=True)
    if 'd' in Q: # killed and stopped holders
        T=mk(lambda T:'mkdir %s/held 2>/dev/null && sleep 30; true'%T); p=subprocess.Popen([B,'build'],cwd=T+'/a',stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,start_new_session=True); until(lambda:os.path.isdir(T+'/held')); q=subprocess.Popen([B,'build'],cwd=T+'/b',stdout=open(T+'/o','w'),stderr=subprocess.STDOUT); until(lambda:'Waiting' in rd(T+'/o'),3); s=time.time(); p.kill(); p.wait(); q.wait(60); el=time.time()-s
        try: os.killpg(p.pid,signal.SIGKILL)
        except OSError: pass
        print(' d holder killed, its command still runs: b exit',q.returncode,'after %.2f s'%el,run(B,T,'b')[2],flush=True)
    if 'e' in Q: # folders that cannot be written
        T=mk(); run(B,T,'a'); run(B,T,'b'); os.remove(T+'/p/lib/rescript/.package.lock.guard') if os.path.exists(T+'/p/lib/rescript/.package.lock.guard') else 0; os.system('chmod -R a-w %s/p'%T); x=run(B,T,'a'); y=run(B,T,'a','build','--check-only'); os.system('chmod -R u+w %s/p'%T)
        os.system('chmod -R a-w %s/a'%T); z=run(B,T,'a'); os.system('chmod -R u+w %s/a'%T); print(' e package read-only:',x,'check',y,'| root read-only:',z,flush=True)
    if 'f' in Q: # Ctrl-C and SIGTERM while it waits; watcher waiting, lock file removed
        T=mk(); run(B,T,'a'); f=open(T+'/p/lib/rescript/.package.lock.guard','a+'); fcntl.flock(f,fcntl.LOCK_EX); out=[]
        for cmd,sig in(('build',signal.SIGINT),('build',signal.SIGTERM),('watch',signal.SIGINT),('watch',signal.SIGTERM),('clean',signal.SIGINT)):
            o=T+'/o%s%d'%(cmd,sig); p=subprocess.Popen([B,cmd],cwd=T+'/b',stdout=open(o,'w'),stderr=subprocess.STDOUT); until(lambda:'Waiting' in rd(o),5); s=time.time(); p.send_signal(sig)
            try: p.wait(8)
            except subprocess.TimeoutExpired: p.kill(); p.wait(); out.append('HANGS')
            out.append((cmd,sig.name,p.returncode,round(time.time()-s,2)))
        f.close(); print(' f',out,'then',run(B,T,'b'),flush=True)
    if 'g' in Q: # clean beside a watcher of the OTHER root, then an edit: does the watcher come right?
        T=mk(); L=open(T+'/log','w'); p=subprocess.Popen([B,'watch'],cwd=T+'/a',stdout=L,stderr=L); until(lambda:'inished' in rd(T+'/log')); time.sleep(.5); c=run(B,T,'b','clean'); left=sorted(os.listdir(T+'/p/src')); w(T+'/a/src/Ma.res','let m = P.c + 5\n'); ok=until(lambda:'5' in rd(T+'/a/src/Ma.a.mjs'),10); time.sleep(.7); print(' g clean b',c[:2],left,'watcher builds after',ok,'| p',sorted(os.listdir(T+'/p/src')),'panicked' in rd(T+'/log'),flush=True); p.terminate(); p.wait()
    if 'h' in Q: # a hook that builds: the same root; another root by a LINK to it; clean; check-only
        for name,cmd in(('same','build'),('other through a link','build ../lnk'),('clean of the other','clean ../b'),('check of the other','build --check-only ../b')):
            T=mk(lambda T:'mkdir %s/once 2>/dev/null && [ "${RV_DEPTH:-0}" -lt 3 ] && RV_DEPTH=$((${RV_DEPTH:-0}+1)) %s %s > %s/in 2>&1; true'%(T,B,cmd,T)); os.symlink('b',T+'/lnk'); x=run(B,T,'a',t=80); print(' h',name,x[:3],'| inner:',' '.join(rd(T+'/in').split())[:170],flush=True)
