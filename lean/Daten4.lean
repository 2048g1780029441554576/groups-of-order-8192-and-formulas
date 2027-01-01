import Suche
namespace Mess
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def t4_1 : T := ⟨4,0x2010003010003020003020103020100,0x1020300,[1],0x2010000,0x1010100⟩
theorem vt4_1 : valid t4_1 = true := by decide +kernel
def t4_2 : T := ⟨4,0x10203010003020203000103020100,0x3020100,[1, 2],0x1000000,0x2020100⟩
theorem vt4_2 : valid t4_2 = true := by decide +kernel
def row4 : List T := [t4_1, t4_2]
end Mess
