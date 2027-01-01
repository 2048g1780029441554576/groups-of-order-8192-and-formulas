import Zeuge
import Daten2
import Daten4
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele2x2 : List T := [t4_1, t4_2]
theorem hvziele2x2 : ∀ b ∈ ziele2x2, valid b = true := by
  simp only [ziele2x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt4_1, vt4_2]
def wZ2_1_2k0 : List Witness := [
  (1,0x100,2),
  (0,0x200,1)]
theorem chkwZ2_1_2k0 : check t2_1 2 ziele2x2 (casesOf t2_1 2) wZ2_1_2k0 = true := by decide +kernel
theorem exZ2_1_2 : Exhaust t2_1 2 ziele2x2 := exhaust_all chkwZ2_1_2k0
end Mess
