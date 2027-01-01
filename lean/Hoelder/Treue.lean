import Hoelder.Zentralisator

/-! Eindeutigkeit des normalen Faktors und des Wirkungsbildes. -/
noncomputable section
namespace Hoelder
open SemidirectProduct

variable {U T V S : Type} [CommGroup U] [Group T] [CommGroup V] [Group S]
  {f : T →* MulAut U} {g : S →* MulAut V}

structure Faith (f : T →* MulAut U) : Prop where
  inj : Function.Injective f
  square : Squarefree (Nat.card (U ⋊[f] T))

omit [CommGroup V] in
lemma cyclic_le_rad {G : Type} [Group G] [IsCyclic U] (i : U →* G)
    (hi : i.range.Normal) : ∀ u, i u ∈ Rad G := by
  have : IsCyclic i.range := isCyclic_of_surjective i.rangeRestrict i.rangeRestrict_surjective
  exact fun u => (Subgroup.le_centralizer_iff.mp (cyclic_centralized i.range))
    (show i u ∈ i.range from ⟨u,rfl⟩)

lemma inl_normal (f : T →* MulAut U) : (inl (φ := f)).range.Normal := by
  rw [range_inl_eq_ker_rightHom]; infer_instance

/-- Jeder normale zyklische Faktor wird in den linken Faktor abgebildet. -/
theorem faithful_cross [IsCyclic U] [IsCyclic V] (hg : Faith g)
    (e : U ⋊[f] T ≃* V ⋊[g] S) (u : U) : (e (inl u)).right = 1 := by
  let i := e.toMonoidHom.comp (inl (φ := f))
  have hi : i.range.Normal := by
    rw [MonoidHom.range_comp]
    exact (inl_normal f).map _ e.surjective
  have hz : e (inl u) ∈ Rad (V ⋊[g] S) := cyclic_le_rad i hi u
  have : Finite (V ⋊[g] S) := Nat.finite_of_card_ne_zero hg.square.ne_zero
  have := cyclic_rad hg.square
  apply hg.inj
  rw [map_one]
  ext v
  have hv := cyclic_le_rad (inl (φ := g)) (inl_normal g) v
  have comm : e (inl u) * inl v = inl v * e (inl u) :=
    congrArg Subtype.val (IsCyclic.commGroup.mul_comm
      (⟨_,hz⟩ : Rad (V ⋊[g] S)) ⟨_,hv⟩)
  have he := congrArg SemidirectProduct.left comm
  rw [mul_left, mul_left, right_inl, map_one, left_inl, MulAut.one_apply, mul_comm v] at he
  exact mul_left_cancel he

variable [IsCyclic U] [IsCyclic V]

lemma faithful_inl (hg : Faith g) (e : U ⋊[f] T ≃* V ⋊[g] S) (u : U) :
    inl (e (inl u)).left = e (inl u) := by
  ext <;> simp [faithful_cross hg e]

def leftIso (hf : Faith f) (hg : Faith g) (e : U ⋊[f] T ≃* V ⋊[g] S) : U ≃* V where
  toFun x := (e (inl x)).left
  invFun x := (e.symm (inl x)).left
  left_inv x := by dsimp only; rw [faithful_inl hg e, e.symm_apply_apply, left_inl]
  right_inv x := by dsimp only; rw [faithful_inl hf e.symm, e.apply_symm_apply, left_inl]
  map_mul' x y := by rw [map_mul, map_mul, mul_left, faithful_cross hg e, map_one]; rfl

theorem aut_comm (a b : MulAut U) : a * b = b * a := by
  apply (IsCyclic.mulAutMulEquiv U).injective
  rw [map_mul, map_mul, mul_comm]

omit [IsCyclic U] in
lemma inl_slide (x : U ⋊[f] T) (y : U) :
    x * inl y = inl (f x.right y) * x := by
  ext <;> simp [mul_comm]

/-- Für gleiche zyklische Faktoren transportiert ein Isomorphismus die
Wirkung ohne Konjugationskorrektur, auch bei gewechseltem Komplement. -/
theorem faithful_action {g : S →* MulAut U} (hf : Faith f) (hg : Faith g)
    (e : U ⋊[f] T ≃* U ⋊[g] S) (x : U ⋊[f] T) : f x.right = g (e x).right := by
  let a : MulAut U := leftIso hf hg e
  apply mul_right_cancel (b := a)
  rw [aut_comm (f x.right)]
  ext y
  have he := congrArg e (inl_slide x y)
  rw [map_mul, map_mul, ← faithful_inl hg e y, ← faithful_inl hg e (f x.right y),
    inl_slide] at he
  exact (inl_inj.mp (mul_right_cancel he)).symm

theorem faithful_image {g : S →* MulAut U} (hf : Faith f) (hg : Faith g)
    (e : U ⋊[f] T ≃* U ⋊[g] S) : f.range = g.range := by
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (faithful_action hf hg e (inr t)).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, (faithful_action hg hf e.symm (inr s)).symm⟩

end Hoelder
