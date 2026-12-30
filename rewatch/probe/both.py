# both.py BIN...: the configurations of both roots change (as one git pull does), then each root is built once; does each root's program still run?
import os,sys,json,subprocess,tempfile,glob
H=os.path.dirname(os.path.abspath(__file__)); os.makedirs(H+'/w',exist_ok=True); RT=os.environ['RESCRIPT_RUNTIME']; NODE='/opt/homebrew/bin/node' if os.path.exists('/opt/homebrew/bin/node') else 'node'
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def go(B,order,inplace,change):
    T=tempfile.mkdtemp(prefix='bo.',dir=H+'/w'); w(T+'/p/rescript.json','{"name":"p","sources":"src"}'); w(T+'/p/src/A.res','let c = 1\n')
    def conf(i,x={}): w(T+'/r%d/rescript.json'%i,json.dumps({'name':'r%d'%i,'sources':'src','dependencies':['p'],'package-specs':{'module':['esmodule','commonjs'][i],'in-source':inplace},'suffix':['.mjs','.cjs'][i],**x}))
    for i in (0,1): conf(i); w(T+'/r%d/src/X%d.res'%(i,i),'Console.log(A.c)\n'); os.makedirs(T+'/r%d/node_modules/@rescript'%i); os.symlink('../../p',T+'/r%d/node_modules/p'%i); os.symlink(RT,T+'/r%d/node_modules/@rescript/runtime'%i)
    def b(i): p=subprocess.run([B,'build'],cwd=T+'/r%d'%i,capture_output=True,text=True); assert p.returncode==0,p.stderr
    def run():
        z=[]
        for i in (0,1):
            f=T+'/r%d/'%i+('' if inplace else 'lib/%s/'%['es6','js'][i])+'src/X%d%s'%(i,['.mjs','.cjs'][i]); p=subprocess.run([NODE,'--preserve-symlinks',f],capture_output=True,text=True); z.append('runs' if p.returncode==0 else 'FAILS: '+next((l for l in p.stderr.splitlines() if 'Error' in l),'?')[:60])
        return z
    b(0); b(1); s=run(); [conf(i,change) for i in (0,1)]; [b(i) for i in order]; a=run(); fs=sorted(os.path.relpath(f,T+'/p') for f in glob.glob(T+'/p/**/A.*js',recursive=True)); [b(i) for i in order]; return s,a,fs,run()
for B in sys.argv[1:]:
    print('==',B.split('/')[-1])
    for order in ((0,1),(1,0)):
        for inp in (True,False):
            for n,c in (('a warning',{'warnings':{'number':'-27'}}),('a dev dependency list',{'dev-dependencies':[]})): print(order,'in source' if inp else 'lib/',n,*go(os.path.abspath(B),order,inp,c),sep=' | ')
