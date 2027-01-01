# Binary name, relative source, preprocessor switches. Assertions are mandatory.
build = {
    'decode': 'parents/eltern', 'groups':'pc/aut', 'columns':'pc/spalten',
    'triple':'pc/eltern', 'fourspace':'pc/raum', 'full':'pc/ganzvoll',
    'extend':'pc/vereine55', 'audit':'pc/audit55', 'mass':'pc/menge',
    'axes':'pc/achseltern', 'dual':'core/vier',
    'one':'core/eins', 'two':'core/zwei', 'graph':'core/k3_eltern',
    'planes':'pairs/k3_formen', 'joint':'pairs/k3_joint COMPARE',
    'pc':'pc/hoch', 'fast':'pc/schnell', 'symbolic':'pc/anbau SIEB',
    'axis':'pc/anbau KETTEN ACHSE ACHSENSIEB SIEB',
    'bridge':'pc/bruecke COMPLETE KONJ', 'four':'pc/vier COMPLETE',
    'inc':'pc/inzidenz', 'carrier':'pc/traeger',
    'stream3':'pc/strom DREI', 'stream4':'pc/strom FLAGGEN KONJ IDKURZ',
    'module':'pc/g_abel', 'sym':'pc/sym', 'nine':'pc/k92',
    'wide':'pc/breit', 'eight':'pc/acht WORT',
    'words':'pc/vier COMPLETE GEGEN WIDE'
}
def compile_cmd(name):
    src,*flags=build[name].split()
    return ['g++','-std=c++20','-O3','-march=native','-fopenmp','-fno-strict-aliasing',
            *['-D'+f for f in flags],'src/'+src+'.cpp','-o','bin/'+name]
