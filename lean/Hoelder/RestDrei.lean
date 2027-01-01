import Hoelder.Kern

noncomputable section
namespace Hoelder
open Gruppen2048

abbrev C3 := Multiplicative (ZMod 3)
abbrev S3 := Equiv.Perm (Fin 3)
variable {G : Type} [Group G] [Finite G] {n : ℕ}

lemma core_index_three (hG : Nat.card G = 2 ^ n * 3) (P : Sylow 2 G) :
    (∃ B : Subgroup G, B.Normal ∧ Nat.card B = 2 ^ n) ↔
      P.toSubgroup.normalCore.index = 3 := by
  obtain ⟨hp, hi⟩ := order_sylow hG (by decide) P
  constructor
  · rintro ⟨B,hB,h⟩
    have hle := (largest_core P).2 B hB (IsPGroup.of_card h)
    have hle' := P.toSubgroup.normalCore_le
    have he := Subgroup.eq_of_le_of_card_ge (hle.trans hle') (hp.trans h.symm).le
    rw [le_antisymm hle' (he ▸ hle), hi]
  · intro hn
    refine ⟨_, P.toSubgroup.normalCore_normal, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) ?_⟩
    exact (congrArg (Nat.card P.toSubgroup.normalCore * ·) hn.symm).trans
      (P.toSubgroup.normalCore.card_mul_index.trans hG)

/-- Exakt die zwei Quotienten zum größten normalen Zweierteiler. -/
theorem quotient_three (hG : Nat.card G = 2 ^ n * 3) (P : Sylow 2 G) :
    ((∃ B : Subgroup G, B.Normal ∧ Nat.card B = 2 ^ n) ↔
      Nonempty ((G ⧸ P.toSubgroup.normalCore) ≃* C3)) ∧
    ((¬ ∃ B : Subgroup G, B.Normal ∧ Nat.card B = 2 ^ n) ↔
      Nonempty ((G ⧸ P.toSubgroup.normalCore) ≃* S3)) := by
  have hc : Nat.card C3 = 3 := Nat.card_zmod 3
  have hs : Nat.card S3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  rw [core_index_three hG P, Subgroup.index_eq_card]
  constructor
  · constructor
    · intro he
      have := isCyclic_of_prime_card he
      exact ⟨mulEquivOfCyclicCardEq (he.trans hc.symm)⟩
    · rintro ⟨e⟩
      exact (Nat.card_congr e.toEquiv).trans hc
  · constructor
    · intro hn
      obtain ⟨B, ⟨e⟩, h1, h2⟩ := remainder_model hG (by decide) P
      have hne : Nat.card B ≠ 3 := fun h => hn ((Nat.card_congr e.toEquiv).trans h)
      have h6 : Nat.card B = 6 := by
        have hle := Nat.le_of_dvd (by decide : 0 < Nat.factorial 3) h2
        change Nat.card B ≤ 6 at hle
        have hpos := Nat.card_pos (α := B)
        omega
      have he := B.eq_top_of_card_eq (h6.trans hs.symm)
      exact ⟨e.trans ((MulEquiv.subgroupCongr he).trans Subgroup.topEquiv)⟩
    · rintro ⟨e⟩ he
      exact (by decide : 6 ≠ 3) (hs.symm.trans ((Nat.card_congr e.toEquiv).symm.trans he))

theorem active_quotients {n : ℕ} (l : Rest n 3 (fun _ => True)) (P : Sylow 2 (Rep l.val)) :
    (normalTwo l ↔ Nonempty ((Rep l.val ⧸ P.toSubgroup.normalCore) ≃* C3)) ∧
    (¬normalTwo l ↔ Nonempty ((Rep l.val ⧸ P.toSubgroup.normalCore) ≃* S3)) :=
  quotient_three (n := n) (card_carrier _) P

end Hoelder
