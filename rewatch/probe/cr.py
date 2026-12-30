# cr.py BIN ROUNDS SEED: a package without a record (KIND none) or with one (edit); both roots build at one time. Exit codes, crashes and messages.
import sys,os,subprocess,re,collections,random,time,par
B,n,seed,kind=os.path.abspath(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; r=random.Random(seed); par.N=12
C=collections.Counter(); first=''; t=time.time(); T,R,P=par.mk('.cjs')
if kind=='edit': [subprocess.run([B,'build'],cwd=q,capture_output=True) for q in R+R]
for k in range(n):
    if time.time()-t>float(os.environ.get('MAX','22')): break
    if kind=='none': T,R,P=par.mk('.cjs')
    par.w(P+'/src/X.res','let x = %d\n'%(k+1)); ps=[]
    for q in r.sample(R,2): ps.append(subprocess.Popen([B,'build'],cwd=q,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)); time.sleep(r.choice([0,0,.003,.01]))
    C['rounds']+=1
    for p in ps:
        o=p.communicate(timeout=30)[0]; C['exit %s'%p.returncode]+=1
        for m in re.findall(r'panicked at [^\n]*|Could not record[^\n]*',o): C[re.sub(r'state of \w+','state of _',m)[:110]]+=1
        if ('panicked' in o or p.returncode<0) and not first: first=o[-700:]
print(B.split('/')[-1],kind,dict(C),first)
