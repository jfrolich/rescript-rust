# par.py BIN...: two roots sharing p, both built at the same time, ROUNDS times: what does each compile? KIND: noop | edit; LAY same or other
import os,sys,json,subprocess,tempfile,re
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']; N=300
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def mk(lay,nest=False):
    T=os.path.realpath(tempfile.mkdtemp(prefix='par.',dir=H+'/w')); R=[T,T+'/x'] if nest else [T+'/a',T+'/b']; P=R[1]+'/p' if nest else T+'/p'
    w(P+'/rescript.json','{"name":"p","sources":"src"}')
    for i in range(N): w(P+'/src/C%d.res'%i,'let c = %d\n'%i)
    w(P+'/src/X.res','let x = 0\n')
    for k,(r,s) in enumerate(zip(R,('.mjs',lay))):
        w(r+'/rescript.json',json.dumps({'name':'r%d'%k,'sources':'src','dependencies':['p'],'package-specs':{'module':'esmodule','in-source':True},'suffix':s})); w(r+'/src/M%d.res'%k,'let m = X.x\n')
        os.makedirs(r+'/node_modules/@rescript'); os.symlink(P,r+'/node_modules/p'); os.symlink(RT,r+'/node_modules/@rescript/runtime')
    return T,R,P
if __name__=='__main__':
    for B in sys.argv[1:]:
        B=os.path.abspath(B)
        for kind in('noop','edit'):
            for lay in('.mjs','.cjs'):
                T,R,P=mk(lay); [subprocess.run([B,'build'],cwd=r,capture_output=True) for r in R+R]; out=[]
                for n in range(8):
                    if kind=='edit': w(P+'/src/X.res','let x = %d\n'%(n+1))
                    ps=[subprocess.Popen([B,'build'],cwd=r,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) for r in R]
                    out.append('/'.join((re.findall(r'Compiled (\d+)',p.communicate()[0]) or ['-'])[0] for p in ps))
                print(B.split('/')[-1],kind,lay,out,flush=True)
