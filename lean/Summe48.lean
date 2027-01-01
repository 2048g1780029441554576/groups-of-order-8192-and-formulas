import Trennung
import Daten48
import Summe24
import R24x2
import Summe16
import R16x3
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step24x2 : Step ziele8x3 2 ziele24x2 := by
  refine ⟨?_,hvziele24x2⟩
  simp only [ziele8x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt24_2,by decide,exZ24_2_2⟩, ⟨vt24_3,by decide,exZ24_3_2⟩, ⟨vt24_9,by decide,exZ24_9_2⟩, ⟨vt24_10,by decide,exZ24_10_2⟩, ⟨vt24_11,by decide,exZ24_11_2⟩, ⟨vt24_13,by decide,exZ24_13_2⟩, ⟨vt24_15,by decide,exZ24_15_2⟩⟩
theorem step16x3 : Step row16 3 ziele16x3 := by
  refine ⟨?_,hvziele16x3⟩
  simp only [row16, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt16_1,by decide,exZ16_1_3⟩, ⟨vt16_2,by decide,exZ16_2_3⟩, ⟨vt16_3,by decide,exZ16_3_3⟩, ⟨vt16_4,by decide,exZ16_4_3⟩, ⟨vt16_5,by decide,exZ16_5_3⟩, ⟨vt16_6,by decide,exZ16_6_3⟩, ⟨vt16_7,by decide,exZ16_7_3⟩, ⟨vt16_8,by decide,exZ16_8_3⟩, ⟨vt16_9,by decide,exZ16_9_3⟩, ⟨vt16_10,by decide,exZ16_10_3⟩, ⟨vt16_11,by decide,exZ16_11_3⟩, ⟨vt16_12,by decide,exZ16_12_3⟩, ⟨vt16_13,by decide,exZ16_13_3⟩, ⟨vt16_14,by decide,exZ16_14_3⟩⟩
theorem norm48 : NormalRow 4 ziele16x3 := threeStep all16 step16x3
theorem all48 : All 48 row48 := by
  refine mixedStep norm24 norm48 ?_ step24x2
  simp only [ziele16x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel
theorem ok48 : ∀ t ∈ row48, valid t = true ∧ t.n = 48 := by
  simp only [row48, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt48_1, vt48_2, vt48_3, vt48_4, vt48_5, vt48_6, vt48_7, vt48_8, vt48_9, vt48_10, vt48_11, vt48_12, vt48_13, vt48_14, vt48_15, vt48_16, vt48_17, vt48_18, vt48_19, vt48_20, vt48_21, vt48_22, vt48_23, vt48_24, vt48_25, vt48_26, vt48_27, vt48_28, vt48_29, vt48_30, vt48_31, vt48_32, vt48_33, vt48_34, vt48_35, vt48_36, vt48_37, vt48_38, vt48_39, vt48_40, vt48_41, vt48_42, vt48_43, vt48_44, vt48_45, vt48_46, vt48_47, vt48_48, vt48_49, vt48_50, vt48_51, vt48_52]
  decide
theorem sep48 : (row48.map sig).Nodup := by decide +kernel
theorem census48 : Census 48 row48 := ⟨all48,ok48,sep48⟩
theorem groups48 : Gruppen2048.numberOfGroups 48 = 52 := census48.count
end Mess
