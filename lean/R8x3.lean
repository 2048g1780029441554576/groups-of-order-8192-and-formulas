import Zeuge
import Daten8
import Daten24
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ziele8x3 : List T := [t24_2, t24_3, t24_9, t24_10, t24_11, t24_13, t24_15]
theorem hvziele8x3 : ∀ b ∈ ziele8x3, valid b = true := by
  simp only [ziele8x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, vt24_2, vt24_3, vt24_9, vt24_10, vt24_11, vt24_13, vt24_15]
def wZ8_1_3k0 : List Witness := [
  (0,0xf06150c03120900,8)]
theorem chkwZ8_1_3k0 : check t8_1 3 ziele8x3 (casesOf t8_1 3) wZ8_1_3k0 = true := by decide +kernel
theorem exZ8_1_3 : Exhaust t8_1 3 ziele8x3 := exhaust_all chkwZ8_1_3k0
def wZ8_2_3k0 : List Witness := [
  (2,0xf12150c03060900,4)]
theorem chkwZ8_2_3k0 : check t8_2 3 ziele8x3 (casesOf t8_2 3) wZ8_2_3k0 = true := by decide +kernel
theorem exZ8_2_3 : Exhaust t8_2 3 ziele8x3 := exhaust_all chkwZ8_2_3k0
def wZ8_3_3k0 : List Witness := [
  (3,0x1714110e09060300,2)]
theorem chkwZ8_3_3k0 : check t8_3 3 ziele8x3 (casesOf t8_3 3) wZ8_3_3k0 = true := by decide +kernel
theorem exZ8_3_3 : Exhaust t8_3 3 ziele8x3 := exhaust_all chkwZ8_3_3k0
def wZ8_4_3k0 : List Witness := [
  (4,0xf12150c03060900,4),
  (1,0x1514161701020300,4),
  (1,0x1517161403020100,4),
  (1,0x1716141503020100,4),
  (1,0x1416171501020300,4),
  (1,0x1617151401020300,4),
  (1,0x1614151703020100,4),
  (1,0x1715141601020300,4),
  (1,0x1415171603020100,4)]
theorem chkwZ8_4_3k0 : check t8_4 3 ziele8x3 (casesOf t8_4 3) wZ8_4_3k0 = true := by decide +kernel
theorem exZ8_4_3 : Exhaust t8_4 3 ziele8x3 := exhaust_all chkwZ8_4_3k0
def wZ8_5_3k0 : List Witness := [
  (6,0x15120f0c09060300,2),
  (5,0x14170e1109060300,2),
  (5,0x1417110e06090300,2),
  (5,0x1714110e09060300,2),
  (5,0x17140e1106090300,2),
  (5,0xe11141709060300,2),
  (5,0x110e141706090300,2),
  (5,0xe11171406090300,2),
  (5,0x110e171409060300,2),
  (5,0x140e090317110600,2),
  (5,0x903140e17110600,2),
  (5,0x3090e1417110600,2),
  (5,0xe14030917110600,2),
  (5,0x3061114170e0900,2),
  (5,0x6031411170e0900,2),
  (5,0x11140306170e0900,2),
  (5,0x14110603170e0900,2),
  (5,0xe14090311170600,2),
  (5,0x309140e11170600,2),
  (5,0x140e030911170600,2),
  (5,0x9030e1411170600,2),
  (5,0x141103060e170900,2),
  (5,0x111406030e170900,2),
  (5,0x30614110e170900,2),
  (5,0x60311140e170900,2),
  (5,0x306170e11140900,2),
  (5,0x140e171109030600,2),
  (5,0x1411170e06030900,2),
  (5,0x9031711140e0600,2),
  (5,0x603170e14110900,2),
  (5,0x30917110e140600,2),
  (5,0xe14171103090600,2),
  (5,0x1114170e03060900,2),
  (5,0x6030e1711140900,2),
  (5,0xe14111709030600,2),
  (5,0x11140e1706030900,2),
  (5,0x3091117140e0600,2),
  (5,0x3060e1714110900,2),
  (5,0x140e111703090600,2),
  (5,0x14110e1703060900,2),
  (5,0x90311170e140600,2),
  (5,0x170e030611140900,2),
  (5,0x1711140e09030600,2),
  (5,0x170e141106030900,2),
  (5,0x17110903140e0600,2),
  (5,0x171103090e140600,2),
  (5,0x170e111403060900,2),
  (5,0x17110e1403090600,2),
  (5,0x170e060314110900,2),
  (5,0xe17060311140900,2),
  (5,0xe17111406030900,2),
  (5,0x11170e1409030600,2),
  (5,0x11170309140e0600,2),
  (5,0x1117140e03090600,2),
  (5,0xe17141103060900,2),
  (5,0x111709030e140600,2),
  (5,0xe17030614110900,2)]
theorem chkwZ8_5_3k0 : check t8_5 3 ziele8x3 (casesOf t8_5 3) wZ8_5_3k0 = true := by decide +kernel
theorem exZ8_5_3 : Exhaust t8_5 3 ziele8x3 := exhaust_all chkwZ8_5_3k0
end Mess
