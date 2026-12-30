# wt.py BIN: a wait past the limit (2 s) from outside, no hook. holder changes; no id; id of a killed build used again; signals; watch.lock removed in the first wait
import os,sys,fcntl,subprocess,time,signal
import lkf_mk as L
B=os.path.abspath(sys.argv[1]); E={**os.environ,'RESCRIPT_TEST_LOCK_LIMIT_SECONDS':'2'}
def hold(T,name=None,x='p',kind='package'):
    f=open(T+'/%s/lib/rescript/.%s.lock.guard'%(x,kind),'r+'); fcntl.flock(f,fcntl.LOCK_EX); name is None or put(f,name); return f
def put(f,s): f.seek(0); f.write('%-10s'%s); f.flush()
def st(T,cmd,above='',root='b'): return subprocess.Popen([B,*cmd.split()],cwd=T+'/'+root,stdout=open(T+'/o','w'),stderr=subprocess.STDOUT,env={**E,'RESCRIPT_WAITING_BUILDS':above})
def new(): T=L.mk(); L.run(B,T,'a'); return T
def end(q,t=8):
    try: q.wait(t); return q.returncode
    except subprocess.TimeoutExpired: q.kill(); q.wait(); return 'STILL WAITS'
tail=lambda T:[l[:170] for l in L.rd(T+'/o').split('\n') if 'ait' in l or 'Could' in l or 'rror' in l]
for above in('','777777'):
    T=new(); f=hold(T,'111'); q=st(T,'build',above); t=time.time()
    for i in range(8): time.sleep(.8); put(f,str(200+i))
    x=q.poll(); f.close(); print('holder changes each 0.8 s, above',repr(above),'| after 6.4 s',x,'| exit',end(q),tail(T),flush=True)
    T=new(); f=hold(T,''); q=st(T,'build',above); time.sleep(4); x=q.poll(); f.close(); print('no id, above',repr(above),'| after 4 s',x,'| exit',end(q),tail(T),flush=True)
    T=new(); f=hold(T,'111'); q=st(T,'build',above); time.sleep(1.5); put(f,''); time.sleep(.3); put(f,'111'); time.sleep(1.2); x=q.poll(); f.close(); print('the SAME id lets go and holds again, above',repr(above),'| after 3 s',x,'| exit',end(q),tail(T),flush=True)
T=new(); f=hold(T,'777777'); q=st(T,'build','777777'); time.sleep(.05); put(f,'5'); time.sleep(.5); x=q.poll(); f.close(); print('id of a killed build ABOVE stands in the guard 50 ms after the lock is taken |',x,end(q),tail(T),flush=True)
for kind,x in(('package','p'),('build','b')):
    for cmd,sig in(('build',signal.SIGINT),('watch',signal.SIGINT),('watch',signal.SIGTERM),('clean',signal.SIGTERM)):
        T=new(); L.run(B,T,'b'); f=hold(T,'9',x,kind); q=st(T,cmd); time.sleep(3); a=q.poll(); q.send_signal(sig); r=end(q,3); f.close(); print(kind,cmd,sig.name,'past the limit | before',a,'after',r,tail(T),flush=True)
    T=new(); L.run(B,T,'b'); f=hold(T,'9',x,kind); q=st(T,'watch'); time.sleep(3); g=T+'/b/lib/rescript/watch.lock'; print(kind,'watch.lock there',os.path.exists(g),end=' '); os.path.exists(g) and os.remove(g); r=end(q,4); f.close(); print('removed in the FIRST wait, 4 s later:',r,flush=True)
T=new(); q=st(T,'watch'); L.until(lambda:'inished' in L.rd(T+'/o')); time.sleep(.6); f=hold(T,'9'); L.w(T+'/b/src/Mb.res','let m = P.c + 4\n'); time.sleep(3.5); L.w(T+'/b/src/Mb.res','let m = P.c + 5\n'); time.sleep(.5); f.close(); ok=L.until(lambda:'5' in L.rd(T+'/b/src/Mb.b.mjs'),8); print('a running watcher waits past the limit, a save during it: right',ok,tail(T)); q.terminate(); print('  exit',end(q))
print('WTDONE')
