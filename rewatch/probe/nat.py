# nat.py BIN ROUNDS SEED STATE(cleaned|record): no process is held. b starts, X is saved as v2 at a random moment, a starts at a random moment; one layout. Then a builds: is X.mjs v2?
import sys,os,subprocess,random,time,par
B,n,seed,st=os.path.abspath(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; r=random.Random(seed)
T,R,P=par.mk('.mjs'); E=lambda q:subprocess.run([B,'build'],cwd=q,capture_output=True); [E(q) for q in R+R]; bad=0; mid=0; done=0; t0=time.time()
rd=lambda:open(P+'/src/X.mjs').read()
for k in range(n):
    if time.time()-t0>float(os.environ.get('MAX','50')): break
    if st=='cleaned': par.w(P+'/rescript.json','{"name":"p","sources":"src"}'+' '*(k%50+1))
    par.w(P+'/src/X.res','let x = %d\n'%(2*k+100001))
    b=subprocess.Popen([B,'build'],cwd=R[1],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); time.sleep(r.random()*.06)
    par.w(P+'/src/X.res','let x = %d\n'%(2*k+100002)); time.sleep(r.choice([0,0,r.random()*.02]))
    a=subprocess.Popen([B,'build'],cwd=R[0],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); a.wait(); b.wait(); w='= %d;'%(2*k+100002); mid+=w not in rd()
    E(R[0]); bad+=w not in rd(); E(R[1]); E(R[0]); done+=1
print(B.split('/')[-1],st,'rounds',done,'old text right after both',mid,'STALE after the next build of a',bad,flush=True)
