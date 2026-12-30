# ks.py BIN SEED: root r with p and q; an edit, a build killed at a random moment, a build, a second build: does the second compile 0? What did the first say?
import sys,os,subprocess,random,time,re,json,collections,tempfile,sqlite3
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']
from par import w
B=os.path.abspath(sys.argv[1]); r=random.Random(int(sys.argv[2])); T=os.path.realpath(tempfile.mkdtemp(prefix='ks.',dir=H+'/w'))
for p in 'pq':
    w(T+'/%s/rescript.json'%p,'{"name":"%s","sources":"src"%s}'%(p,',"dependencies":["p"]' if p=='q' else ''))
    for i in range(4): w(T+'/%s/src/%s%d.res'%(p,p.upper(),i),'let c = 0\n' if i==0 and p=='p' else 'let c = %s.c\n'%('P%d'%(i-1) if p=='p' else 'P%d'%i))
os.makedirs(T+'/q/node_modules'); os.symlink(T+'/p',T+'/q/node_modules/p')
w(T+'/r/rescript.json',json.dumps({'name':'r','sources':'src','dependencies':['p','q'],'package-specs':{'module':'commonjs','in-source':True},'suffix':'.cjs'})); w(T+'/r/src/X.res','let x = Q1.c\n')
os.makedirs(T+'/r/node_modules/@rescript'); [os.symlink(T+'/'+p,T+'/r/node_modules/'+p) for p in 'pq']; os.symlink(RT,T+'/r/node_modules/@rescript/runtime'); os.makedirs(T+'/q/node_modules/@rescript'); os.symlink(RT,T+'/q/node_modules/@rescript/runtime'); os.makedirs(T+'/p/node_modules/@rescript'); os.symlink(RT,T+'/p/node_modules/@rescript/runtime')
def b(): x=subprocess.run([B,'build'],cwd=T+'/r',capture_output=True,text=True); o=x.stdout+x.stderr; return (re.findall(r'Compiled (\d+)',o) or ['-'])[0],o
b(); C=collections.Counter(); t0=time.time(); n=0; first=''
D=[]
while time.time()-t0<float(os.environ.get('MAX','35')):
    n+=1
    for _ in range(r.choice([1,2])): m=r.choice(['p/src/P0','p/src/P2','q/src/Q1']); w(T+'/%s.res'%m,'let c = %d\nlet z = %d\n'%(r.randrange(2),n))
    if r.random()<.4: w(T+'/p/rescript.json','{"name":"p","sources":"src"}'+' '*(n%40))
    sfx=['.cjs','.js','.res.js'][n%3]; w(T+'/r/rescript.json',json.dumps({'name':'r','sources':'src','dependencies':['p','q'],'package-specs':{'module':'commonjs','in-source':True},'suffix':sfx}))
    old=lambda:sorted(f for p in 'pq' for f in os.listdir(T+'/'+p+'/src') if f.endswith('js') and f[2:]!=sfx)
    k=subprocess.Popen([B,'build'],cwd=T+'/r',stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); d=r.random()*.05; time.sleep(d); kd=k.poll() is None; k.kill(); k.wait(); left=[p+f[14:] for p in 'pqr' for f in os.listdir(T+'/'+p+'/lib/rescript') if f.startswith('rescript.sqlite') and f!='rescript.sqlite']; C['left a file']+=bool(left)
    a,oa=(lambda x:((re.findall(r'Compiled (\d+)',x.stdout+x.stderr) or ['-'])[0],x.stdout+x.stderr))(subprocess.run([B,'-vv','build'],cwd=T+'/r',capture_output=True,text=True)); o1=old(); z,oz=b(); o2=old(); b(); o3=old(); C['old files after build 1']+=bool(o1); C['after 2']+=bool(o2); C['after 3']+=bool(o3); C['old files, journal left']+=bool(o1 and left);
    if o3: [os.remove(T+'/'+f[0].lower()+'/src/'+f) for f in o3]
    C['killed' if kd else 'ended']+=1; C['message']+='Could not' in oa
    if z!='0': C['NOT SETTLED']+=1; D.append((left,a,z,re.findall(r'Another build recorded \w+',oa))); 0
    elif b()[0]!='0': C['third']+=1
print(B.split('/')[-1],dict(C),)
