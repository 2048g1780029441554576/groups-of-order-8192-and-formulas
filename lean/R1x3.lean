import Zeuge
import Daten1
import Daten3
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele1x3 : List T := [t3_1]
theorem hvziele1x3 : ∀ b ∈ ziele1x3, valid b = true := by
  simp only [ziele1x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt3_1]
def wZ1_1_3k0 : List Witness := [
  (0,0x0,1)]
theorem chkwZ1_1_3k0 : check t1_1 3 ziele1x3 (casesOf t1_1 3) wZ1_1_3k0 = true := by decide +kernel
theorem exZ1_1_3 : Exhaust t1_1 3 ziele1x3 := exhaust_all chkwZ1_1_3k0
end Mess
