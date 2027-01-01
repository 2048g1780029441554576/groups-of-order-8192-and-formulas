import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-! Die Wirkung auf den ungeraden Kern. Die Zielgruppe A kann nichtabelsch sein. -/
namespace Hoelder
open scoped IsMulCommutative

variable {L A X : Type} [Group L] [Group A] [Group X]

/-- Zwei Hebungen stimmen nach Konjugation durch EIN Kernelement überein.
Der Beweis benötigt weder die Auflösbarkeit von L noch einen Schnitt von π. -/
theorem lifts_conjugate [Finite L] (π : A →* X) [IsMulCommutative π.ker]
    (hc : Nat.Coprime (Nat.card π.ker) (Nat.card L))
    (f g : L →* A) (he : ∀ x, π (f x) = π (g x)) :
    ∃ b : π.ker, ∀ x, f x = (b : A) * g x * (b : A)⁻¹ := by
  classical
  let := Fintype.ofFinite L
  let c (x : L) : π.ker := ⟨f x * (g x)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  let ρ (x : L) : MulAut π.ker := MulAut.conjNormal (g x)
  have cocycle (x y : L) : c (x * y) = c x * ρ x (c y) := by
    apply Subtype.ext
    simp only [c, ρ, Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul]
    group
  obtain ⟨b, hb⟩ := (powCoprime hc).surjective (∏ y, c y)
  rw [powCoprime_apply] at hb
  refine ⟨b, fun x => ?_⟩
  have norm : b = c x * ρ x b := by
    apply (powCoprime hc).injective
    simp only [powCoprime_apply, mul_pow, ← map_pow, hb, map_prod]
    calc
      _ = ∏ y, c (x * y) := (Equiv.prod_comp (Equiv.mulLeft x) c).symm
      _ = _ := by simp only [cocycle, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Nat.card_eq_fintype_card]
  have h := congrArg (fun z : π.ker => (z : A)) norm
  simp only [c, ρ, Subgroup.coe_mul, MulAut.conjNormal_apply] at h
  calc
    _ = (f x * (g x)⁻¹ * (g x * (b : A) * (g x)⁻¹)) * g x * (b : A)⁻¹ := by group
    _ = _ := by rw [← h]

/-- Wechsel der Quelle und innere Konjugation im Ziel. -/
def actionRel (L A : Type) [Group L] [Group A] : Setoid (L →* A) where
  r f g := ∃ (e : L ≃* L) (a : A), ∀ x, f x = a * g (e x) * a⁻¹
  iseqv := {
    refl := fun f => ⟨MulEquiv.refl _, 1, fun x => by simp⟩
    symm := by
      rintro f g ⟨e, a, h⟩
      refine ⟨e.symm, a⁻¹, fun x => ?_⟩
      rw [h, e.apply_symm_apply]
      group
    trans := by
      rintro f g j ⟨e, a, h⟩ ⟨d, b, k⟩
      refine ⟨e.trans d, a * b, fun x => ?_⟩
      rw [h, k, MulEquiv.trans_apply]
      group
  }

/-- Das Ziel wird punktweise festgehalten. -/
def sourceRel (L X : Type) [Group L] [Group X] : Setoid (L →* X) where
  r f g := ∃ e : L ≃* L, ∀ x, f x = g (e x)
  iseqv := {
    refl := fun f => ⟨MulEquiv.refl _, fun _ => rfl⟩
    symm := by
      rintro f g ⟨e, h⟩
      exact ⟨e.symm, fun x => by rw [h, e.apply_symm_apply]⟩
    trans := by
      rintro f g j ⟨e, h⟩ ⟨d, k⟩
      exact ⟨e.trans d, fun x => by rw [h, k, MulEquiv.trans_apply]⟩
  }

section Projection
variable [Finite L] {Y : Type} [CommGroup Y] (π : A →* Y)
    [IsMulCommutative π.ker] (hc : Nat.Coprime (Nat.card π.ker) (Nat.card L))

include hc in
theorem project_iff (f g : L →* A) :
    (actionRel L A).r f g ↔ (sourceRel L Y).r (π.comp f) (π.comp g) := by
  constructor
  · rintro ⟨e, a, he⟩
    refine ⟨e, fun x => ?_⟩
    simp only [MonoidHom.comp_apply, he, map_mul, map_inv]
    rw [mul_comm (π a), mul_inv_cancel_right]
  · rintro ⟨e, he⟩
    obtain ⟨b, hb⟩ := lifts_conjugate π hc f (g.comp e.toMonoidHom) he
    exact ⟨e, b, hb⟩

/-- Der Schnitt wird nur für die Surjektivität gebraucht. -/
noncomputable def projectEquiv (hc' : Nat.Coprime (Nat.card π.ker) (Nat.card L))
    (s : Y →* A) (hs : ∀ y, π (s y) = y) :
    Quotient (actionRel L A) ≃ Quotient (sourceRel L Y) := by
  let p : Quotient (actionRel L A) → Quotient (sourceRel L Y) :=
    Quotient.lift (fun f => Quotient.mk _ (π.comp f))
      (fun f g h => Quotient.sound ((project_iff π hc' f g).mp h))
  refine Equiv.ofBijective p ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun f g h => ?_
    exact Quotient.sound ((project_iff π hc' f g).mpr (Quotient.exact h))
  · intro z
    refine Quotient.inductionOn z fun f => ?_
    refine ⟨Quotient.mk _ (s.comp f), ?_⟩
    change Quotient.mk _ (π.comp (s.comp f)) = Quotient.mk _ f
    have eq : π.comp (s.comp f) = f := by ext x; exact hs _
    rw [eq]

end Projection
end Hoelder
