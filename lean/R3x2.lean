import Zeuge
import Daten3
import Daten6
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele3x2 : List T := [t6_1, t6_2]
theorem hvziele3x2 : ∀ b ∈ ziele3x2, valid b = true := by
  simp only [ziele3x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt6_1, vt6_2]
def wZ3_1_2k0 : List Witness := [
  (1,0x20400,3),
  (1,0x40200,1),
  (1,0x20400,1),
  (0,0x20100,3)]
theorem chkwZ3_1_2k0 : check t3_1 2 ziele3x2 (casesOf t3_1 2) wZ3_1_2k0 = true := by decide +kernel
theorem exZ3_1_2 : Exhaust t3_1 2 ziele3x2 := exhaust_all chkwZ3_1_2k0
end Mess
