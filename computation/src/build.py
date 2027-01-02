import os
WINDOWS=os.name=='nt'
# Binary name, relative source, preprocessor switches. Assertions are mandatory.
build = {
    'polar':'free/orbits', 'groups':'cc/classes', 'columns':'pc/spalten',
    'triple':'pc/eltern', 'fourspace':'pc/raum', 'full':'pc/ganzvoll',
    'extend':'pc/vereine55', 'audit':'pc/audit55', 'mass':'pc/menge',
    'axes':'pc/achseltern', 'dual':'core/vier',
    'one':'core/eins', 'two':'core/zwei', 'graph':'core/k3_eltern',
    'joint':'pairs/k3_joint COMPARE',
    'pc':'pc/hoch', 'fast':'pc/schnell', 'symbolic':'pc/anbau SIEB',
    'axis':'pc/anbau KETTEN ACHSE ACHSENSIEB SIEB',
    'bridge':'pc/bruecke COMPLETE KONJ', 'four':'pc/vier COMPLETE KONJ',
    'inc':'pc/inzidenz', 'carrier':'pc/traeger',
    'stream3':'pc/strom DREI', 'stream4':'pc/strom FLAGGEN KONJ IDKURZ',
    'module':'pc/g_abel', 'sym':'pc/sym', 'nine':'pc/k92',
    'wide':'pc/breit', 'eight':'pc/acht WORT',
    'words':'pc/vier COMPLETE GEGEN WIDE'
}
CXX=os.environ.get('CXX','g++')
# GCC for Windows does not align the stack for AVX, so use unaligned moves there.
EXTRA=['-Wa,-muse-unaligned-vector-move','-static','-Wl,--stack,67108864','-include','src/windows.hpp'] if WINDOWS else []
def binary(name):return 'bin/'+name+('.exe' if WINDOWS else '')
def compile_cmd(name):
    src,*flags=build[name].split()
    return [CXX,'-std=c++20','-O3','-march=native','-fopenmp','-fno-strict-aliasing',
            *EXTRA,*['-D'+f for f in flags],'src/'+src+'.cpp','-o',binary(name)]
