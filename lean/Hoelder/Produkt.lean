import Hoelder.Bahnen
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable

namespace Hoelder
open SemidirectProduct

/-- Der größte normale ungerade Teiler ist trivial. -/
def OddFree (L : Type) [Group L] : Prop :=
  ∀ B : Subgroup L, B.Normal → Odd (Nat.card B) → B = ⊥

lemma odd_dvd {a b : ℕ} (h : Odd b) (d : a ∣ b) : Odd a :=
  Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr h).of_dvd_left d)

variable {K L K' L' : Type} [Group K] [Group L] [Group K'] [Group L']
  {f : L →* MulAut K} {g : L' →* MulAut K'}

lemma free_iso (e : L ≃* L') (h : OddFree L) : OddFree L' := by
  intro B hB hb
  have he := h (B.map e.symm.toMonoidHom) (hB.map _ e.symm.surjective)
    (odd_dvd hb (B.card_map_dvd _))
  apply eq_bot_iff.mpr
  intro b hmem
  have h1 : e.symm b ∈ B.map e.symm.toMonoidHom := ⟨b, hmem, rfl⟩
  rw [he, Subgroup.mem_bot] at h1
  exact Subgroup.mem_bot.mpr (e.symm.injective (h1.trans (map_one e.symm).symm))

lemma solvable_iso (e : L ≃* L') : Group.IsSolvable L ↔ Group.IsSolvable L' :=
  ⟨fun _ => Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
   fun _ => Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

lemma solvable_product [Group.IsSolvable K] (f : L →* MulAut K) :
    Group.IsSolvable (K ⋊[f] L) ↔ Group.IsSolvable L := by
  constructor
  · intro h
    exact Group.isSolvable_of_surjective (f := rightHom (φ := f)) rightHom_surjective
  · intro h
    exact Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

/-- Ein Isomorphismus kann den ungeraden Kern nicht in den Quotienten verschieben. -/
lemma cross (e : K ⋊[f] L ≃* K' ⋊[g] L') (hk : Odd (Nat.card K)) (hl : OddFree L')
    (x : K) : (e (inl x)).right = 1 := by
  let p := (rightHom (φ := g)).comp e.toMonoidHom
  have hp : Function.Surjective p := rightHom_surjective.comp e.surjective
  let B := (inl (φ := f)).range
  have hn : B.Normal := by unfold B; rw [range_inl_eq_ker_rightHom]; infer_instance
  have hb : Odd (Nat.card B) := odd_dvd hk (Subgroup.card_range_dvd _)
  have he := hl _ (hn.map p hp) (odd_dvd hb (B.card_map_dvd _))
  have hm : p (inl x) ∈ B.map p := ⟨inl x, ⟨x, rfl⟩, rfl⟩
  rw [he, Subgroup.mem_bot] at hm
  exact hm

lemma on_left (e : K ⋊[f] L ≃* K' ⋊[g] L') (hk : Odd (Nat.card K)) (hl : OddFree L')
    (x : K) : inl (e (inl x)).left = e (inl x) := by
  ext <;> simp [cross e hk hl]

lemma on_right (e : K ⋊[f] L ≃* K' ⋊[g] L') (hk : Odd (Nat.card K)) (hl : OddFree L')
    (x : K ⋊[f] L) : (e x).right = (e (inr x.right)).right := by
  calc
    _ = (e (inl x.left * inr x.right)).right := by rw [inl_left_mul_inr_right]
    _ = _ := by rw [map_mul, mul_right, cross e hk hl, one_mul]

def kernelEquiv (e : K ⋊[f] L ≃* K' ⋊[g] L') (hk : Odd (Nat.card K)) (hl : OddFree L)
    (hk' : Odd (Nat.card K')) (hl' : OddFree L') : K ≃* K' where
  toFun x := (e (inl x)).left
  invFun x := (e.symm (inl x)).left
  left_inv x := by dsimp only; rw [on_left e hk hl', e.symm_apply_apply, left_inl]
  right_inv x := by dsimp only; rw [on_left e.symm hk' hl, e.apply_symm_apply, left_inl]
  map_mul' x y := by
    rw [map_mul, map_mul, mul_left, cross e hk hl', map_one]
    rfl

def quotientEquiv (e : K ⋊[f] L ≃* K' ⋊[g] L') (hk : Odd (Nat.card K)) (hl : OddFree L)
    (hk' : Odd (Nat.card K')) (hl' : OddFree L') : L ≃* L' where
  toFun x := (e (inr x)).right
  invFun x := (e.symm (inr x)).right
  left_inv x := by dsimp only; rw [← on_right e.symm hk' hl, e.symm_apply_apply, right_inr]
  right_inv x := by dsimp only; rw [← on_right e hk hl', e.apply_symm_apply, right_inr]
  map_mul' x y := by rw [map_mul, map_mul, mul_right]

section SameFactors
variable {X : Type} [CommGroup X] {f₁ f₂ : L →* MulAut K}

/-- Es genügt, die induzierte Wirkung in einem abelschen Ziel zu vergleichen.
Die innere Verdrehung hat Ordnung sowohl ein Teiler von |K| als auch von |L|. -/
theorem iso_projects (π : MulAut K →* X) (hk : Odd (Nat.card K)) (hl : OddFree L)
    (hc : Nat.Coprime (Nat.card K) (Nat.card L))
    (e : K ⋊[f₁] L ≃* K ⋊[f₂] L) :
    (sourceRel L X).r (π.comp f₁) (π.comp f₂) := by
  let a : MulAut K := kernelEquiv e hk hl hk hl
  let b := quotientEquiv e hk hl hk hl
  refine ⟨b, fun x => ?_⟩
  let k := (e (inr x)).left
  have twist : a * f₁ x = (MulAut.conj k * f₂ (b x)) * a := by
    ext y
    change (e (inl (f₁ x y))).left = k * f₂ (e (inr x)).right (e (inl y)).left * k⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    have h : e (inl (f₁ x y)) * e (inr x) = e (inr x) * e (inl y) := by
      rw [inl_aut (φ := f₁), map_mul, map_mul, map_inv, map_inv]
      group
    have h' := congrArg SemidirectProduct.left h
    rw [mul_left, cross e hk hl, map_one, mul_left] at h'
    exact h'
  have eq : π (f₁ x) = π (MulAut.conj k) * π (f₂ (b x)) := by
    have h := congrArg π twist
    simp only [map_mul] at h
    rw [mul_comm (π a)] at h
    exact mul_right_cancel h
  have trivial : π (MulAut.conj k) = 1 := by
    have h₁ : π (MulAut.conj k) ^ Nat.card K = 1 := by
      rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]
    have h₂ : π (MulAut.conj k) ^ Nat.card L = 1 := by
      apply mul_right_cancel (b := π (f₂ (b x)) ^ Nat.card L)
      rw [← mul_pow, ← eq, one_mul, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
        pow_card_eq_one', pow_card_eq_one', map_one, map_one, map_one, map_one]
    simpa [hc.gcd_eq_one] using (pow_gcd_eq_one.mpr ⟨h₁, h₂⟩)
  simpa only [MonoidHom.comp_apply, trivial, one_mul] using eq

lemma action_iso (hr : (actionRel L (MulAut K)).r f₁ f₂) :
    Nonempty (K ⋊[f₁] L ≃* K ⋊[f₂] L) := by
  obtain ⟨b, a, h⟩ := hr
  refine ⟨SemidirectProduct.congr a.symm b (fun x => ?_)⟩
  rw [h]
  ext y
  simp [MulAut.mul_apply, MulAut.inv_apply]

theorem product_iff [Finite L] (π : MulAut K →* X) [IsMulCommutative π.ker]
    (hk : Odd (Nat.card K)) (hl : OddFree L)
    (hc : Nat.Coprime (Nat.card K) (Nat.card L))
    (hi : Nat.Coprime (Nat.card π.ker) (Nat.card L)) :
    Nonempty (K ⋊[f₁] L ≃* K ⋊[f₂] L) ↔
      (sourceRel L X).r (π.comp f₁) (π.comp f₂) :=
  ⟨fun ⟨e⟩ => iso_projects π hk hl hc e,
   fun h => action_iso ((project_iff π hi _ _).mpr h)⟩

end SameFactors
end Hoelder
