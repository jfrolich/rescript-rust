# reread.py BIN...: what a build that waited sees of changes made while it waited (hold p's lock from outside; no hook)
import os,sys,json,fcntl,time,subprocess
import lkf_mk as L
from par import w
for B in map(os.path.abspath,sys.argv[1:]):
    for name in('source folder added to p','dependency q dropped from a, new n added','suffix of a','source of p edited','module added to p','a module deleted from p','p gets a flag -warn-error +27'):
        T=L.mk(); L.run(B,T,'a'); f=open(T+'/p/lib/rescript/.package.lock.guard','a+'); fcntl.flock(f,fcntl.LOCK_EX)
        w(T+'/p/src/P.res','let c = 11\n')
        p=subprocess.Popen([B,'build'],cwd=T+'/a',stdout=open(T+'/o','w'),stderr=subprocess.STDOUT); w1=L.until(lambda:'Waiting' in L.rd(T+'/o'),5); time.sleep(.2); suf='.a.mjs'
        ca=json.load(open(T+'/a/rescript.json')); exp='c = 11;'
        if name.startswith('source folder'): w(T+'/p/more/New.res','let n = 7\n'); w(T+'/p/rescript.json',json.dumps({'name':'p','sources':['src','more']})); w(T+'/a/src/Ma.res','let m = P.c + New.n\n')
        elif name.startswith('dep'):
            w(T+'/n/rescript.json','{"name":"n","sources":"src"}'); w(T+'/n/src/New.res','let n = 7\n'); os.symlink(T+'/n',T+'/a/node_modules/n'); ca['dependencies']=['p','n']; w(T+'/a/rescript.json',json.dumps(ca)); w(T+'/a/src/Ma.res','let m = P.c + New.n\n')
        elif name.startswith('suffix'): ca['suffix']=suf='.z.mjs'; w(T+'/a/rescript.json',json.dumps(ca))
        elif name.startswith('source of'): w(T+'/p/src/P.res','let c = 222\n'); exp='c = 222;'
        elif name.startswith('module'): w(T+'/p/src/New.res','let n = 7\n'); w(T+'/a/src/Ma.res','let m = P.c + New.n\n')
        elif name.startswith('a module'): os.remove(T+'/p/src/P.res'); w(T+'/a/src/Ma.res','let m = Q.c\n'); exp=''
        else: w(T+'/p/rescript.json',json.dumps({'name':'p','sources':'src','warnings':{'error':'+27'}})); w(T+'/p/src/P.res','let c = 11\nlet f = x => 1\n')
        f.close(); p.wait(30); o=L.rd(T+'/a/src/Ma'+suf); P=L.rd(T+'/p/src/P'+suf); again=L.run(B,T,'a')
        print(os.path.basename(B),'|',name,'| waited',w1,'exit',p.returncode,'p right',exp in P and (exp!='' or not os.path.exists(T+'/p/src/P'+suf)),'New used','New' in o,'| again',again[0],again[2],flush=True)
