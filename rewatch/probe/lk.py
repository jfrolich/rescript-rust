# lk.py BIN...: ONE root, built by its path and through a symlink; then its suffix changes. Are the old files gone?
import os,sys,json,subprocess,tempfile,glob
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; os.makedirs(H+'/w',exist_ok=True)
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def go(B,how):
    T=tempfile.mkdtemp(prefix='lk.',dir=H+'/w'); w(T+'/p/rescript.json','{"name":"p","sources":"src"}'); w(T+'/p/src/A.res','let c = 1\n'); w(T+'/r/src/X.res','let x = A.c\n'); os.makedirs(T+'/r/node_modules/@rescript'); os.symlink('../../p',T+'/r/node_modules/p'); os.symlink(RT,T+'/r/node_modules/@rescript/runtime'); os.symlink('r',T+'/l')
    conf=lambda s:w(T+'/r/rescript.json',json.dumps({'name':'r','sources':'src','dependencies':['p'],'package-specs':{'module':'esmodule','in-source':True},'suffix':s}))
    b=lambda cwd,*a:subprocess.run([B,'build',*a],cwd=cwd,capture_output=True,text=True).returncode
    x=lambda:{'cwd':lambda:b(T+'/l'),'arg':lambda:b(T,'l'),'arg abs':lambda:b(T,T+'/l'),'PWD':lambda:subprocess.run('cd %s/l && %s build'%(T,B),shell=True,capture_output=True).returncode,'case':lambda:b(T,'R')}[how]()
    conf('.mjs'); r=[b(T+'/r'),x()]; conf('.js'); r+=[b(T+'/r')]; a=sorted(os.path.basename(f) for f in glob.glob(T+'/p/src/*js')); r+=[x()]; return r,a,sorted(os.path.basename(f) for f in glob.glob(T+'/p/src/*js')+glob.glob(T+'/r/src/*js'))
for B in sys.argv[1:]:
    for h in ('cwd','PWD','arg','arg abs','case'): print(B.split('/')[-1],h,*go(os.path.abspath(B),h),sep=' | ')
