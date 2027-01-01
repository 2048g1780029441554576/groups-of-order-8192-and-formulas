import Hoelder.Zentralisator

/-! In einer endlichen abelschen Gruppe zählen wir Elemente gegebener Ordnung.
Bei quadratfreier Ordnung t ist jede Untergruppe der Ordnung t zyklisch. -/
noncomputable section
namespace Hoelder
open Subgroup

abbrev Exact (A : Type) [Group A] (t : ℕ) := {x : A // orderOf x = t}
abbrev Images (A : Type) [Group A] (t : ℕ) := {B : Subgroup A // Nat.card B = t}

variable {A : Type} [CommGroup A] {a b t : ℕ}

lemma eq_of_powers (hc : Nat.Coprime a b) {x y : A} (ha : x ^ a = y ^ a)
    (hb : x ^ b = y ^ b) : x = y := by
  have he : (x/y) ^ a.gcd b = 1 := pow_gcd_eq_one.mpr
    ⟨by rw [div_pow, div_eq_one, ha], by rw [div_pow, div_eq_one, hb]⟩
  simpa only [hc.gcd_eq_one, pow_one, div_eq_one] using he

theorem exact_mul [Finite A] (ha : a ≠ 0) (hb : b ≠ 0) (hc : Nat.Coprime a b) :
    Nat.card (Exact A (a*b)) = Nat.card (Exact A a) * Nat.card (Exact A b) := by
  rw [← Nat.card_prod]
  apply le_antisymm
  · let f (z : Exact A (a*b)) : Exact A a × Exact A b :=
      (⟨z.val ^ b, by rw [orderOf_pow_of_dvd hb (by rw [z.property]; exact dvd_mul_left _ _),
        z.property, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hb)]⟩,
       ⟨z.val ^ a, by rw [orderOf_pow_of_dvd ha (by rw [z.property]; exact dvd_mul_right _ _),
        z.property, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]⟩)
    exact Nat.card_le_card_of_injective f fun x y h => Subtype.ext (eq_of_powers hc
      (congrArg (fun p => p.2.val) h) (congrArg (fun p => p.1.val) h))
  · let f (z : Exact A a × Exact A b) : Exact A (a*b) :=
      ⟨z.1.val * z.2.val, by
        have h : Commute z.1.val z.2.val := mul_comm _ _
        rw [h.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [z.1.property, z.2.property]),
          z.1.property, z.2.property]⟩
    apply Nat.card_le_card_of_injective f
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    have e : x.val * y.val = z.val * w.val := congrArg Subtype.val h
    have h1 (v : Exact A a) : v.val ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp v.property.dvd
    have h2 (v : Exact A b) : v.val ^ b = 1 := orderOf_dvd_iff_pow_eq_one.mp v.property.dvd
    have h3 := congrArg (· ^ b) e
    simp only [mul_pow, h2, mul_one] at h3
    have hz : x = z := Subtype.ext (eq_of_powers hc ((h1 x).trans (h1 z).symm) h3)
    subst z
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))

lemma exact_cyclic (B : Type) [Group B] [Finite B] [IsCyclic B] (hB : Nat.card B = t) :
    Nat.card (Exact B t) = t.totient := by
  classical
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, hB])

def generatorEquiv (A : Type) [CommGroup A] [Finite A] (t : ℕ) :
    (Σ B : Images A t, Exact B.val t) ≃ Exact A t := by
  let f (z : Σ B : Images A t, Exact B.val t) : Exact A t :=
    ⟨z.2.val.val, (Subgroup.orderOf_coe _).trans z.2.property⟩
  have hgen (B : Images A t) (x : Exact B.val t) : zpowers x.val.val = B.val := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr x.val.property) ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, x.property, B.property]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨B,x⟩ ⟨D,y⟩ h
    have e : x.val.val = y.val.val := congrArg Subtype.val h
    have hb : B = D := Subtype.ext ((hgen B x).symm.trans ((congrArg zpowers e).trans (hgen D y)))
    subst D
    rw [show x = y from Subtype.ext (Subtype.ext e)]
  · rintro ⟨x,hx⟩
    let B : Images A t := ⟨zpowers x,(Nat.card_zpowers x).trans hx⟩
    let b : B.val := ⟨x, mem_zpowers x⟩
    exact ⟨⟨B, ⟨b, (Subgroup.orderOf_coe b).symm.trans hx⟩⟩, rfl⟩

theorem exact_generators (A : Type) [CommGroup A] [Finite A] (hs : Squarefree t) :
    Nat.card (Exact A t) = Nat.card (Images A t) * t.totient := by
  classical
  let _ := Fintype.ofFinite (Images A t)
  rw [← Nat.card_congr (generatorEquiv A t), Nat.card_sigma]
  have h (B : Images A t) : Nat.card (Exact B.val t) = t.totient := by
    have := cyclic_abelian (G := B.val) (by rwa [B.property])
    exact exact_cyclic _ B.property
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end Hoelder
