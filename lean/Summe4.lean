import Trennung
import Daten4
import Summe2
import R2x2
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step2x2 : Step row2 2 ziele2x2 := by
  refine ⟨?_,hvziele2x2⟩
  simp only [row2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨vt2_1,by decide,exZ2_1_2⟩
theorem all4 : All 4 row4 := by
  exact twoStep (k := 1) all2 step2x2
theorem ok4 : ∀ t ∈ row4, valid t = true ∧ t.n = 4 := by
  simp only [row4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt4_1, vt4_2]
  decide
theorem sep4 : (row4.map sig).Nodup := by decide +kernel
theorem census4 : Census 4 row4 := ⟨all4,ok4,sep4⟩
theorem groups4 : Gruppen2048.numberOfGroups 4 = 2 := census4.count
end Mess
