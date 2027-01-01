import Hoelder.Summe

noncomputable section
namespace Hoelder
attribute [local instance] restFintype

abbrev Epi (L Y : Type) [Group L] [Group Y] := {f : L →* Y // Function.Surjective f}

def epiRel (L Y : Type) [Group L] [Group Y] : Setoid (Epi L Y) :=
  Setoid.comap Subtype.val (sourceRel L Y)

variable {L Y : Type} [Group L] [Group Y]

def includeImage (H : Subgroup Y) (f : Epi L H) := H.subtype.comp f.val

lemma image_exact (H : Subgroup Y) (f : Epi L H) : (includeImage H f).range = H := by
  rw [includeImage, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr f.property,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

lemma same_image {f g : L →* Y} (h : (sourceRel L Y).r f g) : f.range = g.range := by
  obtain ⟨e, he⟩ := h
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, (he x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, by rw [he, e.apply_symm_apply]⟩

/-- Zerlegung nach der tatsächlichen Bilduntergruppe, ohne Zielwechsel. -/
def imageEquiv (L Y : Type) [Group L] [Group Y] :
    (Σ H : Subgroup Y, Quotient (epiRel L H)) ≃ Quotient (sourceRel L Y) := by
  let f : (Σ H : Subgroup Y, Quotient (epiRel L H)) → Quotient (sourceRel L Y) :=
    fun z => Quotient.mk _ (includeImage z.1 z.2.out)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨H, a⟩ ⟨J, b⟩ h
    have hr : (sourceRel L Y).r (includeImage H a.out) (includeImage J b.out) :=
      Quotient.exact h
    have he := same_image hr
    rw [image_exact, image_exact] at he
    subst J
    obtain ⟨e, h'⟩ := hr
    have hab : a = b := by
      refine a.out_eq.symm.trans (Eq.trans ?_ b.out_eq)
      apply Quotient.sound
      exact ⟨e, fun x => Subtype.ext (h' x)⟩
    rw [hab]
  · intro z
    refine Quotient.inductionOn z fun g => ?_
    let y : Epi L g.range := ⟨g.rangeRestrict, g.rangeRestrict_surjective⟩
    let a := Quotient.mk (epiRel L g.range) y
    refine ⟨⟨g.range, a⟩, ?_⟩
    have h : (epiRel L g.range).r a.out y := Quotient.exact a.out_eq
    obtain ⟨e, he⟩ := h
    change Quotient.mk _ (includeImage g.range a.out) = Quotient.mk _ g
    apply Quotient.sound
    exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

def E (P : Prop → Prop) (n d : ℕ) (Y : Type) [Group Y] :=
  ∑ l : Rest n d P, Nat.card (Quotient (epiRel (Rep l.val) Y))

theorem epi_congr {Z : Type} [Group Z] (e : Y ≃* Z) (P : Prop → Prop) (n d : ℕ) :
    E P n d Y = E P n d Z := by
  unfold E
  apply Finset.sum_congr rfl
  intro l _
  let a : Epi (Rep l.val) Y ≃ Epi (Rep l.val) Z := {
    toFun f := ⟨e.toMonoidHom.comp f.val, e.surjective.comp f.property⟩
    invFun f := ⟨e.symm.toMonoidHom.comp f.val, e.symm.surjective.comp f.property⟩
    left_inv f := Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply _)
    right_inv f := Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply _)
  }
  apply Nat.card_congr
  refine Quotient.congr a fun f g => ?_
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun x => congrArg e (hb x)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun x => e.injective (hb x)⟩

theorem weight_images (P : Prop → Prop) (n d u : ℕ) [NeZero u]
    [Fintype (Subgroup (X u))] :
    W P n d u = ∑ H : Subgroup (X u), E P n d H := by
  unfold W E
  rw [Finset.sum_comm (f := fun (H : Subgroup (X u)) (l : Rest n d P) => Nat.card (Quotient (epiRel (Rep l.val) H)))]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Nat.card_congr (imageEquiv (Rep l.val) (X u)), Nat.card_sigma]

end Hoelder
