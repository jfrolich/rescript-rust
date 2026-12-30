# lk2.py BIN...: one root reached in several ways. Build by the real path, by the other way, suffix changes, build by the real path:
# files of the old suffix in p AND in the root itself? rows of each record? does a build by the other way right after one by the real path compile anything? warnings the same?
import os,sys,json,subprocess,tempfile,glob,sqlite3,re
H=os.path.dirname(os.path.abspath(__file__)); RT=os.environ['RESCRIPT_RUNTIME']
def w(p,t): os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t)
def go(B,how):
    T=os.path.realpath(tempfile.mkdtemp(prefix='lk.',dir=H+'/w')); D=T+'/a/b/r'; w(T+'/p/rescript.json','{"name":"p","sources":"src"}'); w(T+'/p/src/A.res','let c = 1\nlet g = () => { let unused = 1\n 2 }\n'); w(D+'/src/X.res','let x = A.c\n'); os.makedirs(D+'/node_modules/@rescript'); os.symlink(T+'/p',D+'/node_modules/p'); os.symlink(RT,D+'/node_modules/@rescript/runtime')
    via=D
    if how=='link beside': os.symlink('r',T+'/a/b/l'); via=T+'/a/b/l'
    if how=='link elsewhere': os.symlink('a/b/r',T+'/l'); via=T+'/l'
    if how=='link deeper': os.makedirs(T+'/x/y/z'); os.symlink(D,T+'/x/y/z/l'); via=T+'/x/y/z/l'
    if how=='middle': os.symlink('a',T+'/m'); via=T+'/m/b/r'
    if how=='case': via=T+'/A/b/R'
    if how=='dotdot': via=T+'/a/b/r/../r'
    if how=='slash': via=T+'/a//b/./r/'
    conf=lambda s:w(D+'/rescript.json',json.dumps({'name':'r','sources':'src','dependencies':['p'],'package-specs':{'module':'esmodule','in-source':True},'suffix':s}))
    out=[]
    def b(d):
        q=subprocess.run([B,'build',d],cwd=T,capture_output=True,text=True); o=q.stdout+q.stderr; out.append((q.returncode,(re.findall(r'Compiled (\d+)',o) or ['-'])[0],o.count('unused value')))
    conf('.mjs'); b(D); b(via); b(D); conf('.js'); b(D); old=[os.path.basename(f) for f in glob.glob(T+'/p/src/*.mjs')+glob.glob(D+'/src/*.mjs')]
    conf('.cjs'); b(via); conf('.res.js'); b(D); old2=[os.path.basename(f) for d in (T+'/p/src/',D+'/src/') for f in glob.glob(d+'*js') if not f.endswith('.res.js')]
    if how.startswith('link'): os.remove(via); conf('.mjs'); b(D)
    rows=[[r[0] for r in sqlite3.connect(d+'/lib/rescript/rescript.sqlite').execute('select config from roots')] for d in (T+'/p',D)]
    return out,old,old2,rows
for B in sys.argv[1:]:
    print('##',B.split('/')[-1])
    for h in ('same','link beside','link elsewhere','link deeper','middle','case','dotdot','slash'): print(' ',h,*go(os.path.abspath(B),h),sep=' | ')
