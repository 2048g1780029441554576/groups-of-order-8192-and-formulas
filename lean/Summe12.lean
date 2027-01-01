import Trennung
import Daten12
import Summe6
import R6x2
import Summe4
import R4x3
namespace Mess
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem step6x2 : Step ziele2x3 2 ziele6x2 := by
  refine ⟨?_,hvziele6x2⟩
  simp only [ziele2x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨vt6_2,by decide,exZ6_2_2⟩
theorem step4x3 : Step row4 3 ziele4x3 := by
  refine ⟨?_,hvziele4x3⟩
  simp only [row4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨vt4_1,by decide,exZ4_1_3⟩, ⟨vt4_2,by decide,exZ4_2_3⟩⟩
theorem norm12 : NormalRow 2 ziele4x3 := threeStep all4 step4x3
theorem all12 : All 12 row12 := by
  refine mixedStep norm6 norm12 ?_ step6x2
  simp only [ziele4x3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel
theorem ok12 : ∀ t ∈ row12, valid t = true ∧ t.n = 12 := by
  simp only [row12, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, vt12_1, vt12_2, vt12_3, vt12_4, vt12_5]
  decide
theorem sep12 : (row12.map sig).Nodup := by decide +kernel
theorem census12 : Census 12 row12 := ⟨all12,ok12,sep12⟩
theorem groups12 : Gruppen2048.numberOfGroups 12 = 5 := census12.count
end Mess
