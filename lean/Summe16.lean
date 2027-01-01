import Trennung
import Daten16
import Summe8
import R8x2
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step8x2 : Step row8 2 ziele8x2 := by
  refine ⟨?_,hvziele8x2⟩
  simp only [row8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt8_1,by decide,exZ8_1_2⟩, ⟨vt8_2,by decide,exZ8_2_2⟩, ⟨vt8_3,by decide,exZ8_3_2⟩, ⟨vt8_4,by decide,exZ8_4_2⟩, ⟨vt8_5,by decide,exZ8_5_2⟩⟩
theorem all16 : All 16 row16 := by
  exact twoStep (k := 3) all8 step8x2
theorem ok16 : ∀ t ∈ row16, valid t = true ∧ t.n = 16 := by
  simp only [row16, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt16_1, vt16_2, vt16_3, vt16_4, vt16_5, vt16_6, vt16_7, vt16_8, vt16_9, vt16_10, vt16_11, vt16_12, vt16_13, vt16_14]
  decide
theorem sep16 : (row16.map sig).Nodup := by decide +kernel
theorem census16 : Census 16 row16 := ⟨all16,ok16,sep16⟩
theorem groups16 : Gruppen2048.numberOfGroups 16 = 14 := census16.count
end Mess
