"""Build a separate counting executable. Never modify the installed GAP package."""
from pathlib import Path
import os, subprocess, re, json, shutil, tempfile
def compile_pq(out,gap):
    lib=Path(os.environ['ANUPQ_SRC']).resolve()
    assert (lib/'include/config.h').is_file(), 'Use a configured source tree'
    assert '#define HAVE_GMP 1' in (lib/'include/config.h').read_text()
    files=re.findall(r'src/[a-zA-Z0-9_]+\.c\b',(lib/'Makefile.am').read_text())
    assert len(set(files))==len(files)>100
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        tmp=Path(tmp)
        (tmp/'src').mkdir()
        for f in files:shutil.copyfile(lib/f,tmp/f)
        subprocess.run(['patch','--batch','--fuzz=0','-p1','-i',Path(__file__).with_name('count.patch').resolve()],cwd=tmp,check=True)
        subprocess.run(['gcc','-O3','-std=gnu17','-DHAVE_CONFIG_H','-DGAP_LINK_VIA_FILE',
                        '-DGAP','-DSTANDARD_PCP','-DGROUP','-DANUPQ_GAP_EXEC='+json.dumps(gap),
                        '-I',lib/'include',*files,'-lgmp','-lm','-o',tmp/'pq'],cwd=tmp,check=True)
        shutil.copy2(tmp/'pq',out.with_suffix('.tmp'))
        out.with_suffix('.tmp').replace(out)
