import Trennung
import Daten1
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all1 : All 1 row1 := by
  exact base vt1_1 rfl
theorem ok1 : ∀ t ∈ row1, valid t = true ∧ t.n = 1 := by
  simp only [row1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt1_1]
  rfl
theorem sep1 : (row1.map sig).Nodup := by decide +kernel
theorem census1 : Census 1 row1 := ⟨all1,ok1,sep1⟩
theorem groups1 : Gruppen2048.numberOfGroups 1 = 1 := census1.count
end Mess
