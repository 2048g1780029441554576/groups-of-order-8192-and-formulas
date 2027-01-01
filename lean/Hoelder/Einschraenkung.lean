import Hoelder.Treue

/-! Die Einschränkung auf den zyklischen Faktor spaltet. Ihr Kern besteht
aus inneren Automorphismen, die von diesem Faktor induziert werden. -/
noncomputable section
namespace Hoelder
open SemidirectProduct
variable {U T : Type} [CommGroup U] [Group T] {f : T →* MulAut U}

def scalars [IsCyclic U] (f : T →* MulAut U) : MulAut U →* MulAut (U ⋊[f] T) where
  toFun a := SemidirectProduct.congr a (MulEquiv.refl _) fun x => aut_comm a (f x)
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsCyclic U]

def restrict (hf : Faith f) : MulAut (U ⋊[f] T) →* MulAut U where
  toFun e := leftIso hf hf e
  map_one' := rfl
  map_mul' e a := by
    ext x
    change (e (a (inl x))).left = (e (inl (a (inl x)).left)).left
    rw [faithful_inl hf a]

theorem restrict_split (hf : Faith f) (a : MulAut U) : restrict hf (scalars f a) = a := by
  ext; rfl

omit [IsCyclic U] in
lemma kernel_ab (f : T →* MulAut U) :
    IsMulCommutative (rightHom (φ := f)).ker := by
  rw [← range_inl_eq_ker_rightHom]
  apply IsMulCommutative.of_comm
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  apply Subtype.ext
  exact ((map_mul inl x y).symm.trans (congrArg _ (mul_comm x y))).trans (map_mul inl y x)

theorem restrict_inner [Finite T] (hf : Faith f) (e : MulAut (U ⋊[f] T))
    (he : restrict hf e = 1) : ∃ u : U, e = MulAut.conj (inl u) := by
  have hc : Nat.Coprime (Nat.card U) (Nat.card T) := by
    apply Nat.coprime_iff_isRelPrime.mpr
    apply IsRelPrime.of_squarefree_mul
    simpa only [SemidirectProduct.card] using hf.square
  have hd : Nat.card (rightHom (φ := f)).ker ∣ Nat.card U := by
    rw [← range_inl_eq_ker_rightHom]; exact Subgroup.card_range_dvd _
  have := kernel_ab f
  obtain ⟨b,hb⟩ := lifts_conjugate (rightHom (φ := f)) (hc.of_dvd_left hd)
    (e.toMonoidHom.comp inr) inr (fun x => hf.inj (faithful_action hf hf e (inr x)).symm)
  obtain ⟨u, hu⟩ : b.val ∈ (inl (φ := f)).range :=
    by rw [range_inl_eq_ker_rightHom]; exact b.property
  have hleft (x : U) : e (inl x) = inl x := by
    rw [← faithful_inl hf e]
    exact congrArg inl (DFunLike.congr_fun he x)
  refine ⟨u, ?_⟩
  have hfix (x : U) : MulAut.conj (inl (φ := f) u) (inl x) = inl x := by
    rw [MulAut.conj_apply, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  apply MulEquiv.ext
  intro x
  rw [← inl_left_mul_inr_right x, map_mul, map_mul, hleft, hfix]
  congr 1
  rw [MulAut.conj_apply, hu]
  exact hb _

theorem restrict_ker [Finite T] (hf : Faith f) :
    (restrict hf).ker = (MulAut.conj.comp (inl (φ := f))).range := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu⟩ := restrict_inner hf e he
    exact ⟨u,hu.symm⟩
  · rintro ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    ext x
    change (inl (φ := f) u * inl x * (inl u)⁻¹).left = x
    rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right, left_inl]

theorem restrict_abelian [Finite T] (hf : Faith f) : IsMulCommutative (restrict hf).ker := by
  rw [restrict_ker hf]
  have := isCyclic_of_surjective (MulAut.conj.comp (inl (φ := f))).rangeRestrict
    (MonoidHom.rangeRestrict_surjective _)
  exact IsMulCommutative.of_comm IsCyclic.commGroup.mul_comm

theorem restrict_dvd [Finite T] (hf : Faith f) :
    Nat.card (restrict hf).ker ∣ Nat.card U := by
  rw [restrict_ker hf]
  exact Subgroup.card_range_dvd _

end Hoelder
