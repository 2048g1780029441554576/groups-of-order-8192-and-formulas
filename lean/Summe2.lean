import Trennung
import Daten2
import Summe1
import R1x2
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step1x2 : Step row1 2 ziele1x2 := by
  refine ⟨?_,hvziele1x2⟩
  simp only [row1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨vt1_1,by decide,exZ1_1_2⟩
theorem all2 : All 2 row2 := by
  exact twoStep (k := 0) all1 step1x2
theorem ok2 : ∀ t ∈ row2, valid t = true ∧ t.n = 2 := by
  simp only [row2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt2_1]
  rfl
theorem sep2 : (row2.map sig).Nodup := by decide +kernel
theorem census2 : Census 2 row2 := ⟨all2,ok2,sep2⟩
theorem groups2 : Gruppen2048.numberOfGroups 2 = 1 := census2.count
end Mess
