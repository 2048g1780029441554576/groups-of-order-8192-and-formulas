import Zeuge
import Daten4
import Daten12
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele4x3 : List T := [t12_2, t12_3, t12_5]
theorem hvziele4x3 : ∀ b ∈ ziele4x3, valid b = true := by
  simp only [ziele4x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt12_2, vt12_3, vt12_5]
def wZ4_1_3k0 : List Witness := [
  (0,0x3060900,4)]
theorem chkwZ4_1_3k0 : check t4_1 3 ziele4x3 (casesOf t4_1 3) wZ4_1_3k0 = true := by decide +kernel
theorem exZ4_1_3 : Exhaust t4_1 3 ziele4x3 := exhaust_all chkwZ4_1_3k0
def wZ4_2_3k0 : List Witness := [
  (2,0x9060300,2),
  (1,0x80b0300,1),
  (1,0xb080300,1)]
theorem chkwZ4_2_3k0 : check t4_2 3 ziele4x3 (casesOf t4_2 3) wZ4_2_3k0 = true := by decide +kernel
theorem exZ4_2_3 : Exhaust t4_2 3 ziele4x3 := exhaust_all chkwZ4_2_3k0
end Mess
