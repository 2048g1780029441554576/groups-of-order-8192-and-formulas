import Zeuge
import Daten6
import Daten12
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele6x2 : List T := [t12_1, t12_2, t12_3, t12_4, t12_5]
theorem hvziele6x2 : ∀ b ∈ ziele6x2, valid b = true := by
  simp only [ziele6x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt12_1, vt12_2, vt12_3, vt12_4, vt12_5]
def wZ6_2_2k0 : List Witness := [
  (4,0xb0409020700,3),
  (1,0xa0806040200,1),
  (4,0xb0409020700,1),
  (1,0xa0806040200,3),
  (4,0x70209040b00,1),
  (1,0x20406080a00,1),
  (3,0x50403020100,6),
  (0,0xa0402090600,1)]
theorem chkwZ6_2_2k0 : check t6_2 2 ziele6x2 (casesOf t6_2 2) wZ6_2_2k0 = true := by decide +kernel
theorem exZ6_2_2 : Exhaust t6_2 2 ziele6x2 := exhaust_all chkwZ6_2_2k0
end Mess
