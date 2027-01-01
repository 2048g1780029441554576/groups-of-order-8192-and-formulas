import Trennung
import Daten6
import Summe3
import R3x2
import Summe2
import R2x3
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step3x2 : Step ziele1x3 2 ziele3x2 := by
  refine ⟨?_,hvziele3x2⟩
  simp only [ziele1x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨vt3_1,by decide,exZ3_1_2⟩
theorem step2x3 : Step row2 3 ziele2x3 := by
  refine ⟨?_,hvziele2x3⟩
  simp only [row2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨vt2_1,by decide,exZ2_1_3⟩
theorem norm6 : NormalRow 1 ziele2x3 := threeStep all2 step2x3
theorem all6 : All 6 row6 := by
  refine mixedStep norm3 norm6 ?_ step3x2
  simp only [ziele2x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel
theorem ok6 : ∀ t ∈ row6, valid t = true ∧ t.n = 6 := by
  simp only [row6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt6_1, vt6_2]
  decide
theorem sep6 : (row6.map sig).Nodup := by decide +kernel
theorem census6 : Census 6 row6 := ⟨all6,ok6,sep6⟩
theorem groups6 : Gruppen2048.numberOfGroups 6 = 2 := census6.count
end Mess
