import Zeuge
import Daten1
import Daten2
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele1x2 : List T := [t2_1]
theorem hvziele1x2 : ∀ b ∈ ziele1x2, valid b = true := by
  simp only [ziele1x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt2_1]
def wZ1_1_2k0 : List Witness := [
  (0,0x0,1)]
theorem chkwZ1_1_2k0 : check t1_1 2 ziele1x2 (casesOf t1_1 2) wZ1_1_2k0 = true := by decide +kernel
theorem exZ1_1_2 : Exhaust t1_1 2 ziele1x2 := exhaust_all chkwZ1_1_2k0
end Mess
