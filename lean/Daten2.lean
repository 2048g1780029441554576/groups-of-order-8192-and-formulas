import Suche
namespace Mess
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def t2_1 : T := ⟨2,0x10100,0x100,[1],0x0,0x100⟩
theorem vt2_1 : valid t2_1 = true := by decide +kernel
def row2 : List T := [t2_1]
end Mess
