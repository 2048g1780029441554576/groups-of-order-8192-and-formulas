"""Build the kernels and regenerate every input except the calibration table."""
from engine import *
from build import compile_cmd,build,binary
import re
def prepare(s,full):
    py=[sys.executable,'-B']
    from catalogue import pairs
    def cmd(key,argv,deps=(),*,feed=None,out=None,files=(),nt=1,mb=256,pri=50):
        def fn(k,t):s.call(k,argv,t,feed=feed,out=out)
        return s.register(key,fn,deps,nt,mb,pri,list(files)+([out] if out else []))
    for name in build:
        if name=='words' and not s.args.cross:continue
        cmd('cc-'+name,compile_cmd(name),files=[binary(name)],mb=1350 if name in ('wide','fast') else 950,
            pri=90 if name in ('groups','polar','columns','full','triple','fourspace','extend') else 44)
    cmd('plans',py+['src/plan.py'],files=[W/f for f in 'plan plan4 plan5 module k3_gl k3_plan pair_plan eins_plan'.split()],pri=95)
    cmd('gl10',py+['src/gl.py','10'],out=W/'e_gl')
    cmd('gl8',py+['src/gl.py','8'],out=W/'gl')
    cmd('twospaces',py+['src/zwei.py',*range(2,10)],files=[W/f'zwei{d}' for d in range(2,10)],pri=96)
    for d in range(2,8):
        files=[W/f'p{d}{e}' for n,h,e in pairs() if d==h]
        cmd(f'polar-{d}',['bin/polar',d],['cc-polar'],files=files+[L/f'polar-{d}.err'],pri=99)
    classdeps=[]
    for n,d,e in pairs():
        key=f'ccsmall-{d}{e}'
        cmd(key,['bin/groups',e],['cc-groups','plans',f'polar-{d}'],
            feed=W/f'p{d}{e}',out=W/f'c{d}{e}',pri=98)
        classdeps.append(key)
    cmd('classes',py+['src/catalogue.py'],classdeps,
        files=[W/f for f in ('eltern.txt','klein.txt','stabilisatoren.txt')]+[L/'classes.out'],pri=97)
    cmd('planes',py+['src/planes.py'],['sp5','sp6','sp7'],files=[W/f'k3_K{i}' for i in range(2,7)]+[L/'planes.out'],pri=98)
    for e in [6,7]:
        cmd('dual'+str(e),['bin/dual',e],['cc-dual'],out=W/('eltern4'+str(e)))
    for d in range(5,8):
        cmd('sp'+str(d),['bin/columns',11-d,d],['cc-columns'],out=W/f'sp{d}{11-d}',pri=95)
    def add_classes(a,dep):
        f='G'+(a[1:] if a.startswith('E') else a)+'_0'
        cmd('groups-'+a,['bin/groups',a[-1]],['cc-groups',dep,'plans'],feed=W/a,out=W/f,mb=300,pri=96)
    for d in range(3,8 if full else 6):
        x=f'E{d}3'
        cmd(x,['bin/triple',d],['cc-triple','twospaces','sp'+str(max(d,5))],out=W/x,pri=90)
        if d!=6:add_classes(x,x)
        if d<=6:
            y=f'E{d}4'
            cmd(y,['bin/fourspace',d,1],['cc-fourspace',x,'sp'+str(max(d,5))],out=W/y,mb=950,pri=96)
            add_classes(y,y)
    if not full:return
    for d in (5,6):
        y=f'A{d}{10-d}'
        cmd(y,['bin/axes',d,10-d,1],['cc-axes','classes'],out=W/y,mb=480,pri=85)
        add_classes(y,y)
    cmd('full',['bin/full',1,1,2147483647],['sp5','cc-full'],out=W/'complete.bin',mb=550,pri=98)
    cmd('mass',['bin/mass',5,5],['sp5','cc-mass'],files=[L/'mass.err'])
    def extend(k,t):
        # The binary list and journal have a common durable boundary.
        journal=W/'E55.log'
        if journal.exists():
            data=journal.read_bytes()
            if data and not data.endswith(b'\n'):journal.write_bytes(data[:data.rfind(b'\n')+1])
        if not journal.exists() or not journal.stat().st_size:
            for ext in ('bin','big'):(W/('E55.'+ext)).unlink(missing_ok=True)
        s.call(k,['bin/extend',1,'work/E55','work/complete.bin'],t)
        out,_=s.call(k,['bin/audit','work/E55'],tag='-audit')
        count,big,mass=map(int,out.read_text().splitlines()[0].split()[1::2])
        rows=[r.split() for r in (L/'mass.err').read_text().splitlines() if 'r=' in r]
        assert [x[1] for x in rows]==['r=2','r=3','r=4','r=5']
        assert mass==sum(int(x[-1]) for x in rows)
        assert count*8==(W/'E55.bin').stat().st_size and big*8==(W/'E55.big').stat().st_size
        return count
    s.register('E55',extend,['E54','full','mass','cc-extend','cc-audit'],7,1750,98,[W/'E55.bin',W/'E55.big',W/'E55'])
    add_classes('E55','E55')
