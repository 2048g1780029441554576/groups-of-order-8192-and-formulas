import Suche
namespace Mess
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def t3_1 : T := ⟨3,0x10002000201020100,0x10200,[1],0x10000,0x10100⟩
theorem vt3_1 : valid t3_1 = true := by decide +kernel
def row3 : List T := [t3_1]
end Mess
