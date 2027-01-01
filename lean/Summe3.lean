import Trennung
import Daten3
import Summe1
import R1x3
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step1x3 : Step row1 3 ziele1x3 := by
  refine ⟨?_,hvziele1x3⟩
  simp only [row1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨vt1_1,by decide,exZ1_1_3⟩
theorem norm3 : NormalRow 0 ziele1x3 := threeStep all1 step1x3
theorem all3 : All 3 row3 := by
  intro G _ _ h
  exact norm3 G h ⟨⊥, inferInstance, Subgroup.card_bot⟩
theorem ok3 : ∀ t ∈ row3, valid t = true ∧ t.n = 3 := by
  simp only [row3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt3_1]
  rfl
theorem sep3 : (row3.map sig).Nodup := by decide +kernel
theorem census3 : Census 3 row3 := ⟨all3,ok3,sep3⟩
theorem groups3 : Gruppen2048.numberOfGroups 3 = 1 := census3.count
end Mess
