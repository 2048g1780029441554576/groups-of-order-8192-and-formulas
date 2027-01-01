import Trennung
import Daten24
import Summe12
import R12x2
import Summe8
import R8x3
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step12x2 : Step ziele4x3 2 ziele12x2 := by
  refine ⟨?_,hvziele12x2⟩
  simp only [ziele4x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt12_2,by decide,exZ12_2_2⟩, ⟨vt12_3,by decide,exZ12_3_2⟩, ⟨vt12_5,by decide,exZ12_5_2⟩⟩
theorem step8x3 : Step row8 3 ziele8x3 := by
  refine ⟨?_,hvziele8x3⟩
  simp only [row8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt8_1,by decide,exZ8_1_3⟩, ⟨vt8_2,by decide,exZ8_2_3⟩, ⟨vt8_3,by decide,exZ8_3_3⟩, ⟨vt8_4,by decide,exZ8_4_3⟩, ⟨vt8_5,by decide,exZ8_5_3⟩⟩
theorem norm24 : NormalRow 3 ziele8x3 := threeStep all8 step8x3
theorem all24 : All 24 row24 := by
  refine mixedStep norm12 norm24 ?_ step12x2
  simp only [ziele8x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel
theorem ok24 : ∀ t ∈ row24, valid t = true ∧ t.n = 24 := by
  simp only [row24, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt24_1, vt24_2, vt24_3, vt24_4, vt24_5, vt24_6, vt24_7, vt24_8, vt24_9, vt24_10, vt24_11, vt24_12, vt24_13, vt24_14, vt24_15]
  decide
theorem sep24 : (row24.map sig).Nodup := by decide +kernel
theorem census24 : Census 24 row24 := ⟨all24,ok24,sep24⟩
theorem groups24 : Gruppen2048.numberOfGroups 24 = 15 := census24.count
end Mess
