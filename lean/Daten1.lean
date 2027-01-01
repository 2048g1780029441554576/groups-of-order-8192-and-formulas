import Suche
namespace Mess
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def t1_1 : T := ⟨1,0x0,0x0,[],0x0,0x0⟩
theorem vt1_1 : valid t1_1 = true := by decide +kernel
def row1 : List T := [t1_1]
end Mess
