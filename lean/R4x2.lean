import Zeuge
import Daten4
import Daten8
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele4x2 : List T := [t8_1, t8_2, t8_3, t8_4, t8_5]
theorem hvziele4x2 : ∀ b ∈ ziele4x2, valid b = true := by
  simp only [ziele4x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt8_1, vt8_2, vt8_3, vt8_4, vt8_5]
def wZ4_1_2k0 : List Witness := [
  (1,0x7020500,4),
  (0,0x6040200,1),
  (1,0x7020500,1),
  (0,0x2040600,1),
  (2,0x4070300,1),
  (3,0x7020500,1)]
theorem chkwZ4_1_2k0 : check t4_1 2 ziele4x2 (casesOf t4_1 2) wZ4_1_2k0 = true := by decide +kernel
theorem exZ4_1_2 : Exhaust t4_1 2 ziele4x2 := exhaust_all chkwZ4_1_2k0
def wZ4_2_2k0 : List Witness := [
  (4,0x6040200,1),
  (1,0x6040200,1),
  (1,0x6020400,1),
  (1,0x2060400,1),
  (2,0x6010700,2),
  (2,0x6010700,3),
  (2,0x7060100,2),
  (2,0x7060100,3),
  (2,0x6070100,2),
  (2,0x6070100,3)]
theorem chkwZ4_2_2k0 : check t4_2 2 ziele4x2 (casesOf t4_2 2) wZ4_2_2k0 = true := by decide +kernel
theorem exZ4_2_2 : Exhaust t4_2 2 ziele4x2 := exhaust_all chkwZ4_2_2k0
end Mess
