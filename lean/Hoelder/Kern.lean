import Hoelder.Drei
import Mathlib.Data.Finite.Perm

/-! Der Rest bei primfremdem Faktor m wirkt treu auf m Punkten. Bei m=3
ergibt das die beiden Quotiententypen ohne Klassifikation einfacher Gruppen. -/
noncomputable section
namespace Hoelder
open Gruppen2048

variable {G : Type} [Group G] [Finite G] {r a m : ℕ} [hr : Fact r.Prime]

lemma order_sylow (hG : Nat.card G = r ^ a * m) (hm : r.Coprime m) (P : Sylow r G) :
    Nat.card P = r ^ a ∧ P.toSubgroup.index = m := by
  have ha := P.pow_dvd_card_of_pow_dvd_card (show r ^ a ∣ Nat.card G by rw [hG]; exact dvd_mul_right _ _)
  have hc : Nat.Coprime (Nat.card P) m := by
    obtain ⟨i, hi⟩ := P.isPGroup.exists_card_eq
    rw [hi]
    exact hm.pow_left i
  have hp := dvd_antisymm (hc.dvd_of_dvd_mul_right
    (hG ▸ P.toSubgroup.card_subgroup_dvd_card)) ha
  refine ⟨hp, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P)) ?_⟩
  rw [P.toSubgroup.card_mul_index, hG, hp]

omit [Finite G] hr in
/-- Der Kern der Nebenklassenwirkung ist der größte normale r-Teiler. -/
theorem largest_core (P : Sylow r G) :
    IsPGroup r P.toSubgroup.normalCore ∧
    ∀ B : Subgroup G, B.Normal → IsPGroup r B → B ≤ P.toSubgroup.normalCore := by
  refine ⟨P.isPGroup.to_le P.toSubgroup.normalCore_le, fun B _ hb => ?_⟩
  exact Subgroup.normal_le_normalCore.mpr (hb.le_sylow_of_normal P)

theorem core_free (P : Sylow r G) (B : Subgroup (G ⧸ P.toSubgroup.normalCore))
    (hB : B.Normal) (hb : IsPGroup r B) : B = ⊥ := by
  let K := P.toSubgroup.normalCore
  let f := QuotientGroup.mk' K
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
  have hcard : Nat.card (B.comap f) = Nat.card K * Nat.card B := by
    apply Nat.eq_of_mul_eq_mul_right B.index_pos
    rw [mul_assoc, B.card_mul_index, ← B.index_comap_of_surjective hf, Subgroup.card_mul_index]
    exact (K.card_mul_index.trans rfl).symm
  have hc : IsPGroup r (B.comap f) := by
    obtain ⟨i, hi⟩ := (largest_core P).1.exists_card_eq
    obtain ⟨j, hj⟩ := hb.exists_card_eq
    exact IsPGroup.of_card (n := i + j) (by rw [hcard, hj, pow_add]; exact congrArg (· * r ^ j) hi)
  have hle : B.comap f ≤ K := (largest_core P).2 _ (hB.comap f) hc
  apply eq_bot_iff.mpr
  intro b h
  obtain ⟨x, rfl⟩ := hf b
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hle h))

omit hr in
theorem coset_model (P : Sylow r G) (hi : P.toSubgroup.index = m) :
    ∃ B : Subgroup (Equiv.Perm (Fin m)),
      Nonempty ((G ⧸ P.toSubgroup.normalCore) ≃* B) := by
  let f := MulAction.toPermHom G (G ⧸ P.toSubgroup)
  let e := (Finite.equivFinOfCardEq (P.toSubgroup.index_eq_card.symm.trans hi)).permCongrHom
  refine ⟨f.range.map e.toMonoidHom, ⟨?_⟩⟩
  exact ((QuotientGroup.quotientMulEquivOfEq P.toSubgroup.normalCore_eq_ker).trans
    (QuotientGroup.quotientKerEquivRange f)).trans (e.subgroupMap f.range)

theorem remainder_model (hG : Nat.card G = r ^ a * m) (hm : r.Coprime m) (P : Sylow r G) :
    ∃ B : Subgroup (Equiv.Perm (Fin m)),
      Nonempty ((G ⧸ P.toSubgroup.normalCore) ≃* B) ∧ m ∣ Nat.card B ∧
      Nat.card B ∣ m.factorial := by
  have hi := (order_sylow hG hm P).2
  obtain ⟨B, ⟨e⟩⟩ := coset_model P hi
  refine ⟨B, ⟨e⟩, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card, ← hi]
    exact Subgroup.index_dvd_of_le P.toSubgroup.normalCore_le
  · have hd := B.card_subgroup_dvd_card
    rwa [Nat.card_perm, Nat.card_fin] at hd

end Hoelder
