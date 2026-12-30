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
