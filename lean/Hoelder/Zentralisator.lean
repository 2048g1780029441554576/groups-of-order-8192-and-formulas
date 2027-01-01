import Hoelder.Prim

/-! Der Zentralisator der Kommutatorgruppe ersetzt bei quadratfreier
Ordnung den allgemeinen Fitting-Satz. -/
noncomputable section
namespace Hoelder
open Subgroup
open scoped IsMulCommutative

lemma prime_step {n p : ℕ} (hs : Squarefree n) (hp : p.Prime) (hd : p ∣ n) :
    p.Coprime (n/p) ∧ p ∉ (n/p).primeFactors ∧
      n.primeFactors = insert p (n/p).primeFactors := by
  have hc : p.Coprime (n/p) := Nat.coprime_iff_isRelPrime.mpr
    (IsRelPrime.of_squarefree_mul (by rwa [Nat.mul_div_cancel' hd]))
  have he := Nat.primeFactors_mul hp.ne_zero
    (ne_zero_of_dvd_ne_zero hs.ne_zero (Nat.div_dvd_of_dvd hd))
  rw [Nat.mul_div_cancel' hd, hp.primeFactors, Finset.singleton_union] at he
  exact ⟨hc, fun h => hp.ne_one (hc.eq_one_of_dvd (Nat.dvd_of_mem_primeFactors h)), he⟩

lemma prime_product {n : ℕ} (hs : Squarefree n) : ∏ p ∈ n.primeFactors, p = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 1
    · simp [hn]
    have hp := Nat.minFac_prime hn
    have hd := Nat.minFac_dvd n
    obtain ⟨_, hx, he⟩ := prime_step hs hp hd
    rw [he, Finset.prod_insert hx, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hs.ne_zero) hp.one_lt)
      (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)), Nat.mul_div_cancel' hd]

variable {G : Type} [Group G] [Finite G]

theorem cyclic_abelian (hs : Squarefree (Nat.card G)) [IsMulCommutative G] :
    IsCyclic G := by
  apply IsCyclic.of_exponent_eq_card
  apply Nat.dvd_antisymm Group.exponent_dvd_nat_card
  have hd := Nat.prod_primeFactors_dvd (Monoid.exponent G)
  rwa [Group.primeFactors_exponent_eq_primeFactors_card, prime_product hs] at hd

/-- Sind die Kommutatoren von H zentral in H, ist H abelsch.
Die Abelisierung ist zyklisch aufgrund der Quadratfreiheit. -/
theorem abelian_step (hs : Squarefree (Nat.card G)) (H : Subgroup G)
    (hc : H ≤ centralizer ((⁅H,H⁆ : Subgroup G) : Set G)) : IsMulCommutative H := by
  let f : H →* Group.Abelianization H := Group.Abelianization.of
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective _
  have : Finite (Group.Abelianization H) := Finite.of_surjective f hsurj
  have := cyclic_abelian (hs.squarefree_of_dvd
    ((Subgroup.card_dvd_of_surjective hsurj).trans H.card_subgroup_dvd_card))
  apply f.isMulCommutative_of_isCyclic_of_ker_le_center
  intro z hz
  rw [show f.ker = _root_.commutator H from Group.Abelianization.ker_of _] at hz
  have hz' : (z : G) ∈ (_root_.commutator H).map H.subtype := ⟨z,hz,rfl⟩
  rw [map_commutator_eq, range_subtype] at hz'
  exact mem_center_iff.mpr fun x => Subtype.ext (mem_centralizer_iff.mp (hc x.property) z hz').symm

omit [Finite G] in
lemma cyclic_centralized (H : Subgroup G) [H.Normal] [IsCyclic H] :
    _root_.commutator G ≤ centralizer (H : Set G) := by
  let e := IsCyclic.mulAutMulEquiv H
  let f := e.toMonoidHom.comp (MulAut.conjNormal (H := H))
  intro x hx
  have h : MulAut.conjNormal (H := H) x = 1 := e.injective
    ((MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker f hx)).trans (map_one e).symm)
  apply mem_centralizer_iff.mpr
  intro y hy
  have h' := congrArg (fun a : MulAut H => (a ⟨y,hy⟩ : G)) h
  change x * y * x⁻¹ = y at h'
  exact (mul_inv_eq_iff_eq_mul.mp h').symm

theorem cyclic_derived (hs : Squarefree (Nat.card G)) : IsCyclic (_root_.commutator G) := by
  have := squarefree_solvable hs
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have aux (i : ℕ) (hi : 1 ≤ i) (j : ℕ) (hj : Subgroup.derivedSeries G (i+j) = ⊥) :
      IsCyclic (Subgroup.derivedSeries G i) := by
    induction j generalizing i with
    | zero =>
      rw [Nat.add_zero] at hj
      rw [hj]
      infer_instance
    | succ j ih =>
      have := ih (i+1) (by omega) (by rwa [show i+1+j = i+j.succ by omega])
      have hle : Subgroup.derivedSeries G i ≤ _root_.commutator G := by
        rw [← Subgroup.derivedSeries_one]; exact Subgroup.derivedSeries_antitone G hi
      have := abelian_step hs (Subgroup.derivedSeries G i) (hle.trans
        (cyclic_centralized (Subgroup.derivedSeries G (i+1))))
      exact cyclic_abelian (hs.squarefree_of_dvd (card_subgroup_dvd_card _))
  rw [← Subgroup.derivedSeries_one]
  exact aux 1 le_rfl n (eq_bot_iff.mpr ((Subgroup.derivedSeries_antitone G
    (show n ≤ 1+n by omega)).trans hn.le))

abbrev Rad (G : Type) [Group G] := centralizer (_root_.commutator G : Set G)

theorem cyclic_rad (hs : Squarefree (Nat.card G)) : IsCyclic (Rad G) := by
  have hle : ⁅Rad G, Rad G⁆ ≤ _root_.commutator G := commutator_mono le_top le_top
  have := abelian_step hs (Rad G) (centralizer_le hle)
  exact cyclic_abelian (hs.squarefree_of_dvd (card_subgroup_dvd_card _))

theorem self_rad (hs : Squarefree (Nat.card G)) : centralizer (Rad G : Set G) ≤ Rad G := by
  have := cyclic_derived hs
  exact centralizer_le (cyclic_centralized (_root_.commutator G))

end Hoelder
