import Hoelder.Torsion
import Hoelder.Einschraenkung

/-! Ein Modell je tatsächlicher Bilduntergruppe. -/
noncomputable section
namespace Hoelder
open SemidirectProduct Gruppen2048

variable {u t k : ℕ}

theorem cyc_card (u : ℕ) : Nat.card (Cyc u) = u := Nat.card_zmod _

def autX (u : ℕ) : MulAut (Cyc u) ≃* X u :=
  (IsCyclic.mulAutMulEquiv (Cyc u)).trans (by rw [cyc_card])

def act (B : Subgroup (X u)) : B →* MulAut (Cyc u) :=
  (autX u).symm.toMonoidHom.comp B.subtype

abbrev Model (B : Subgroup (X u)) := Cyc u ⋊[act B] B

lemma model_card (B : Subgroup (X u)) : Nat.card (Model B) = u * Nat.card B := by
  rw [Model, SemidirectProduct.card, cyc_card]

lemma model_faith (B : Subgroup (X u)) (hs : Squarefree (Nat.card (Model B))) :
    Faith (act B) :=
  ⟨(autX u).symm.injective.comp B.subtype_injective, hs⟩

lemma act_recover (B : Subgroup (X u)) : ((act B).range.map (autX u).toMonoidHom) = B := by
  ext x
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact (show autX u ((autX u).symm b.val) ∈ B by rw [MulEquiv.apply_symm_apply]; exact b.property)
  · intro hx
    exact ⟨_, ⟨⟨x,hx⟩,rfl⟩, (autX u).apply_symm_apply x⟩

theorem model_unique (B D : Subgroup (X u)) (hs : Squarefree (Nat.card (Model B)))
    (e : Model B ≃* Model D) : B = D := by
  have he := faithful_image (model_faith B hs)
    (model_faith D (by rwa [← Nat.card_congr e.toEquiv])) e
  exact (act_recover B).symm.trans ((congrArg (fun H : Subgroup (MulAut (Cyc u)) =>
    H.map (autX u).toMonoidHom) he).trans (act_recover D))

/-- Transport einer beliebigen treuen Wirkung auf das feste zyklische Modell. -/
theorem normalize_image {U T : Type} [Group U] [Group T] (f : T →* MulAut U)
    (hf : Function.Injective f) (j : U ≃* Cyc u) :
    ∃ B : Images (X u) (Nat.card T), Nonempty ((U ⋊[f] T) ≃* Model B.val) := by
  let a := (MulAut.congr j).trans (autX u)
  let v := a.toMonoidHom.comp f
  let e : T ≃* v.range := MulEquiv.ofBijective v.rangeRestrict
    ⟨fun _ _ h => hf (a.injective (congrArg Subtype.val h)), v.rangeRestrict_surjective⟩
  refine ⟨⟨v.range, (Nat.card_congr e.toEquiv).symm⟩,
    ⟨SemidirectProduct.congr j e (fun x => ?_)⟩⟩
  have he : act v.range (e x) = MulAut.congr j (f x) :=
    (autX u).symm_apply_apply _
  rw [he]
  ext y
  simp [MulAut.congr_apply]

variable {G : Type} [Group G] [Finite G]

theorem rad_action (hs : Squarefree (Nat.card G)) {T : Subgroup G}
    (hc : (Rad G).IsComplement' T) :
    ∃ f : T →* MulAut (Rad G), Function.Injective f ∧ Nonempty ((Rad G ⋊[f] T) ≃* G) := by
  let f := (MulAut.conjNormal (H := Rad G)).comp T.subtype
  refine ⟨f, ?_, ⟨mulEquivSubgroup hc⟩⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  have e := MonoidHom.mem_ker.mp hx
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Subgroup.disjoint_def.mp hc.disjoint _ x.property
  apply self_rad hs
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  have h := congrArg (fun a : MulAut (Rad G) => (a ⟨y,hy⟩ : G)) e
  change x.val * y * x.val⁻¹ = y at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

/-- Jede Gruppe quadratfreier Ordnung besitzt ein Modell. -/
theorem model_exists (hs : Squarefree k) (hG : Nat.card G = k) :
    ∃ (t : ↥k.divisors) (B : Images (X (k / t.val)) t.val), Nonempty (G ≃* Model B.val) := by
  have hs' : Squarefree (Nat.card G) := hG.symm ▸ hs
  have := cyclic_rad hs'
  have hc : Nat.Coprime (Nat.card (Rad G)) (Rad G).index :=
    Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul (by
      rwa [Subgroup.card_mul_index]))
  obtain ⟨T, ht⟩ := Subgroup.exists_right_complement'_of_coprime hc
  obtain ⟨f, hf, ⟨e⟩⟩ := rad_action hs' ht
  have hm := ht.card_mul_card.trans hG
  let t : ↥k.divisors := ⟨Nat.card T, Nat.mem_divisors.mpr
    ⟨(dvd_mul_left _ _).trans hm.dvd, hs.ne_zero⟩⟩
  have hu : Nat.card (Rad G) = k / Nat.card T := by
    rw [← hm, Nat.mul_div_cancel _ Nat.card_pos]
  let j : Rad G ≃* Cyc (k / Nat.card T) :=
    mulEquivOfCyclicCardEq (hu.trans (cyc_card _).symm)
  obtain ⟨B, ⟨v⟩⟩ := normalize_image f hf j
  exact ⟨t,B,⟨e.symm.trans v⟩⟩

end Hoelder
