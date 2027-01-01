"""Build the kernels and regenerate every input except the calibration table."""
from engine import *
from build import compile_cmd,build
import re
def prepare(s,full):
    py=[sys.executable,'-B']
    gap=[os.environ.get('GAP','gap')]
    def cmd(key,argv,deps=(),*,feed=None,out=None,files=(),nt=1,mb=256,pri=50):
        def fn(k,t):s.call(k,argv,t,feed=feed,out=out)
        return s.register(key,fn,deps,nt,mb,pri,list(files)+([out] if out else []))
    for name in build:
        if name=='words' and not s.args.cross:continue
        cmd('cc-'+name,compile_cmd(name),files=[B/name],mb=1350 if name in ('wide','fast') else 950,
            pri=90 if name in ('planes','groups','decode','columns','full','triple','fourspace','extend') else 44)
    cmd('plans',py+['src/plan.py'],files=[W/f for f in 'plan plan4 plan5 module k3_gl k3_plan pair_plan eins_plan'.split()],pri=95)
    cmd('gl10',py+['src/gl.py','10'],out=W/'e_gl')
    cmd('gl8',py+['src/gl.py','8'],out=W/'gl')
    cmd('twospaces',py+['src/zwei.py',*range(2,10)],files=[W/f'zwei{d}' for d in range(2,10)],pri=96)
    def library(k,t):
        if k=='library':(W/'raw').touch()
        out,err=s.call(k,gap+['src/parents/'+('klein.g' if k=='small' else 'daten.g')],gap=True)
        data=out.read_text()
        assert data.endswith('DONE\n'),err
        if k=='small':write(W/'klein.txt',data[:-5])
        else:assert data=='DONE\n'
    s.register('small',library,mb=500,priority=99,files=[W/'klein.txt'])
    s.register('library',library,mb=500,priority=99,files=[W/'raw'])
    cmd('decode',['bin/decode'],['library','cc-decode'],feed=W/'raw',out=W/'eltern.txt',pri=99)
    def classes(k,t):
        short=k=='classes'
        a=k.removeprefix('groups-')
        src=W/a
        out=W/('stabilisatoren.txt' if short else 'G'+a[1 if a.startswith('E') else 0:]+'_0')
        tasks,_=s.call(k,['bin/groups','small'] if short else ['bin/groups',a[-1],192,0],
                       feed=None if short else src,tag='-generators')
        body=tasks.read_text()
        cmdfile=W/(k+'.g')
        write(cmdfile,Path('src/pc/klasse.g').read_text()+body+'Print("DONE\\n"); QUIT;\n')
        log,err=s.call(k,gap+[cmdfile],gap=True)
        text=log.read_text()
        assert text.endswith('DONE\n'),err
        lines=iter(text.splitlines()[:-1])
        for expr in body.splitlines():
            n,i,d,o,c=map(int,next(lines).split())
            assert expr.startswith(f'ausgabe([{n},{i},{d},{o},[') and c>0
            mass=0
            for _ in range(c):
                w,*g=map(int,next(lines).split())
                assert w>0 and len(g)==d and all(0<x<2**d for x in g)
                mass+=w
            assert mass==o
        assert next(lines,None) is None
        write(out,text[:-5])
        return len(body.splitlines())
    s.register('classes',classes,['decode','small','cc-groups'],mb=640,priority=97,files=[W/'stabilisatoren.txt'])
    cmd('planes',['bin/planes',6,'speichern'],['cc-planes'],files=[W/f'k3_K{i}' for i in range(1,7)],pri=98)
    for e in [6,7]:
        cmd('dual'+str(e),['bin/dual',e],['cc-dual'],out=W/('eltern4'+str(e)))
    for d in range(5,8 if full else 6):
        cmd('sp'+str(d),['bin/columns',11-d,d],['cc-columns'],out=W/f'sp{d}{11-d}',pri=95)
    def add_classes(a,dep):
        f='G'+(a[1:] if a.startswith('E') else a)+'_0'
        s.register('groups-'+a,classes,['cc-groups',dep],mb=660,priority=88,files=[W/f])
    for d in range(3,8 if full else 6):
        x=f'E{d}3'
        cmd(x,['bin/triple',d],['cc-triple','twospaces','sp'+str(max(d,5))],out=W/x,pri=90)
        if d!=6:add_classes(x,x)
        if d<=6:
            y=f'E{d}4'
            cmd(y,['bin/fourspace',d,1],['cc-fourspace',x,'sp'+str(max(d,5))],out=W/y,mb=780,pri=94)
            add_classes(y,y)
    if not full:return
    for d in (5,6):
        y=f'A{d}{10-d}'
        cmd(y,['bin/axes',d,10-d,1],['cc-axes','decode'],out=W/y,mb=480,pri=85)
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
    s.register('E55',extend,['E54','full','mass','cc-extend','cc-audit'],6,1750,98,[W/'E55.bin',W/'E55.big',W/'E55'])
    add_classes('E55','E55')
