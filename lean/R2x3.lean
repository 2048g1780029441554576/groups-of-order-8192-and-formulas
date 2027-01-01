import Zeuge
import Daten2
import Daten6
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele2x3 : List T := [t6_2]
theorem hvziele2x3 : ∀ b ∈ ziele2x3, valid b = true := by
  simp only [ziele2x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt6_2]
def wZ2_1_3k0 : List Witness := [
  (0,0x300,2)]
theorem chkwZ2_1_3k0 : check t2_1 3 ziele2x3 (casesOf t2_1 3) wZ2_1_3k0 = true := by decide +kernel
theorem exZ2_1_3 : Exhaust t2_1 3 ziele2x3 := exhaust_all chkwZ2_1_3k0
end Mess
