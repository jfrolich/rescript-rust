# mv.py BIN...: package p (A, and U that uses A) is used by r0 and r1, both built. A.res moves to another folder of p (mv keeps its time).
# r1 is built, then r0 (twice). Does each root's program run, and does it print what a clean build prints?
import os,sys,json,subprocess,tempfile,shutil
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; os.makedirs(H+'/w',exist_ok=True); NODE=shutil.which('node') or '/opt/homebrew/bin/node'
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def go(B,how,use,order,ins):
    T=tempfile.mkdtemp(prefix='mv.',dir=H+'/w'); w(T+'/p/rescript.json','{"name":"p","sources":{"dir":"src","subdirs":true}}'); w(T+'/p/src/a/A.res','let c = () => 1\n'); w(T+'/p/src/U.res','let u = () => A.c()\n'); w(T+'/p/src/b/K.res','let k = 1\n')
    for i in (0,1):
        w(T+'/r%d/rescript.json'%i,json.dumps({'name':'r%d'%i,'sources':'src','dependencies':['p'],'package-specs':{'module':['esmodule','commonjs'][i],'in-source':ins},'suffix':['.mjs','.cjs'][i]})); w(T+'/r%d/src/X%d.res'%(i,i),'Console.log(%s)\n'%use)
        os.makedirs(T+'/r%d/node_modules/@rescript'%i); os.symlink('../../p',T+'/r%d/node_modules/p'%i); os.symlink(RT,T+'/r%d/node_modules/@rescript/runtime'%i)
    b=lambda i:subprocess.run([B,'build'],cwd=T+'/r%d'%i,capture_output=True,text=True).returncode
    def run(i):
        q=subprocess.run([NODE,'--preserve-symlinks',T+'/r%d/'%i+('' if ins else 'lib/%s/'%['es6','js'][i])+'src/X%d%s'%(i,['.mjs','.cjs'][i])],capture_output=True,text=True); return q.stdout.strip() if q.returncode==0 else 'FAILS'
    b(0); b(1); f=T+'/p/src/a/A.res'; g=T+'/p/src/b/A.res'
    if how=='mv': os.rename(f,g)
    elif how=='mv, edited': os.remove(f); w(g,'let c = () => 2\n')
    elif how=='mv, saved': t=open(f).read(); os.remove(f); w(g,t)
    r=[]
    for i in order: r.append('build r%d rc%d: r0 %s, r1 %s'%(i,b(i),run(0),run(1)))
    return r
for B in sys.argv[1:]:
    print('##',B.split('/')[-1])
    for how in ('mv','mv, saved','mv, edited'):
        for use in ('U.u()','A.c()'):
            for order in ((1,0,0),(0,1,1)): print(' ',how,'|',use,'|',' ; '.join(go(os.path.abspath(B),how,use,order,True)),flush=True)
print('lib/',*[(B.split('/')[-1],go(os.path.abspath(B),'mv','U.u()',(1,0,0),False)) for B in sys.argv[1:]],sep='\n  ')
