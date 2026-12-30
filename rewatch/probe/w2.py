# w2.py BIN...: watchers on two nested roots that BOTH see package p. Builds and modules after each save, output right?, and is it silent afterwards (5 s)?
import os,sys,time,subprocess,re,par
for B in sys.argv[1:]:
    B=os.path.abspath(B)
    for lay in('.mjs','.cjs'):
        T,R,P=par.mk(lay,True); [subprocess.run([B,'build'],cwd=r,capture_output=True) for r in R+R]; ps=[]; logs=[]
        for k,r in enumerate(R): L=T+'/log%d'%k; logs.append(L); f=open(L,'w'); ps.append(subprocess.Popen([B,'-vv','watch'],cwd=r,stdout=f,stderr=f))
        rd=lambda L:open(L,errors='replace').read(); fin=lambda L:len(re.findall(r'inished .*ompil',rd(L)))
        t=time.time()
        while not all(fin(L) for L in logs) and time.time()-t<30: time.sleep(.05)
        time.sleep(1); out=[]
        for n in range(6):
            a=[len(rd(L)) for L in logs]; par.w(P+'/src/X.res','let x = %d\n'%(n+1)); time.sleep(1.5)
            new=[rd(L)[z:] for L,z in zip(logs,a)]; ok=[('= %d;'%(n+1)) in open(P+'/src/X'+s).read() for s in('.mjs',lay)]
            out.append(' '.join('%d build(s) %s full%d'%(len(re.findall(r'inished .*ompil',x)),re.findall(r'Compiled (\d+)',x),x.count('-> full compile')) for x in new)+(' ok' if all(ok) else ' STALE %s'%ok))
        a=[fin(L) for L in logs]; time.sleep(5); b=[fin(L) for L in logs]
        for p in ps: p.terminate(); p.wait()
        print(B.split('/')[-1],lay,'later builds without a save',[y-x for x,y in zip(a,b)],*out,sep='\n   ',flush=True)
