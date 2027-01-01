import Trennung
import Daten8
import Summe4
import R4x2
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step4x2 : Step row4 2 ziele4x2 := by
  refine ⟨?_,hvziele4x2⟩
  simp only [row4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt4_1,by decide,exZ4_1_2⟩, ⟨vt4_2,by decide,exZ4_2_2⟩⟩
theorem all8 : All 8 row8 := by
  exact twoStep (k := 2) all4 step4x2
theorem ok8 : ∀ t ∈ row8, valid t = true ∧ t.n = 8 := by
  simp only [row8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt8_1, vt8_2, vt8_3, vt8_4, vt8_5]
  decide
theorem sep8 : (row8.map sig).Nodup := by decide +kernel
theorem census8 : Census 8 row8 := ⟨all8,ok8,sep8⟩
theorem groups8 : Gruppen2048.numberOfGroups 8 = 5 := census8.count
end Mess
