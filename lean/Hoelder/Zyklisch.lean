import Hoelder.Summe

/-! Für ggT(m,φ(m))=1 werden sämtliche ungeraden Daten bewiesen. -/
noncomputable section
namespace Hoelder
open Gruppen2048 SemidirectProduct

variable {m k : ℕ}

lemma coprime_phi_dvd (hc : Nat.Coprime m m.totient) (h : k ∣ m) :
    Nat.Coprime k k.totient :=
  (hc.of_dvd_left h).of_dvd_right (Nat.totient_dvd_of_dvd h)

theorem cyclic_of_totient {G : Type} [Group G] [Finite G]
    (hs : Squarefree (Nat.card G)) (hc : Nat.Coprime (Nat.card G) (Nat.card G).totient) :
    IsCyclic G := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases h1 : Nat.card G = 1
    · have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
      exact isCyclic_of_subsingleton
    let p := (Nat.card G).minFac
    have hp : Fact p.Prime := ⟨Nat.minFac_prime h1⟩
    let P : Sylow p G := Classical.arbitrary _
    have hP := sylow_card hs (Nat.minFac_dvd _) P
    have cyc : IsCyclic P := isCyclic_of_prime_card hP
    let T := MonoidHom.transferSylow P (cyc.normalizer_le_centralizer rfl)
    have hcomp : T.ker.IsComplement' P := cyc.isComplement' rfl
    have hsize := hcomp.card_mul_card
    have hlt : Nat.card T.ker < n := by
      rw [← h, ← hsize, hP]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt
    have hd := T.ker.card_subgroup_dvd_card
    have : IsCyclic T.ker := ih _ hlt (hs.squarefree_of_dvd hd) (coprime_phi_dvd hc hd) rfl
    have trivial (f : P →* MulAut T.ker) : f = 1 := by
      have hdiv : Nat.card f.range ∣ (Nat.card G).totient := by
        apply dvd_trans f.range.card_subgroup_dvd_card
        rw [IsCyclic.card_mulAut]
        exact Nat.totient_dvd_of_dvd hd
      have he := Nat.eq_one_of_dvd_coprimes hc
        ((Subgroup.card_range_dvd f).trans P.toSubgroup.card_subgroup_dvd_card) hdiv
      apply MonoidHom.ext
      intro x
      have hm : f x ∈ f.range := ⟨x, rfl⟩
      rw [Subgroup.card_eq_one.mp he, Subgroup.mem_bot] at hm
      exact hm
    have hp' : Nat.Coprime (Nat.card T.ker) (Nat.card P) :=
      Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul (hsize.symm ▸ hs))
    have : IsCyclic (T.ker × P) := Group.isCyclic_prod_iff.mpr ⟨inferInstance, cyc, hp'⟩
    have aux (f : P →* MulAut T.ker) : IsCyclic (T.ker ⋊[f] P) := by
      rw [trivial f]
      exact isCyclic_of_surjective mulEquivProd.symm mulEquivProd.symm.surjective
    let e := mulEquivSubgroup hcomp
    exact isCyclic_of_surjective (hH := aux _) e e.surjective

theorem no_source {t u : ℕ} (ht : t ≠ 1) (ht0 : t ≠ 0)
    (hc : Nat.Coprime t u.totient) : H t u = 0 := by
  let r := t.minFac
  have hr : r.Prime := Nat.minFac_prime ht
  have hd : r ∣ t := Nat.minFac_dvd _
  have hh : h r u = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro q hq he
    have hdq := Nat.totient_dvd_of_dvd (Nat.mem_primeFactors.mp hq).2.1
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at hdq
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hc hd (he.trans hdq))
  exact Finset.prod_eq_zero (hr.mem_primeFactors hd ht0) (by simp [hh])

lemma code_one (hc : Nat.Coprime k k.totient) (c : Codes k) : c.1.val = 1 := by
  by_contra hn
  have hdiv := Nat.dvd_of_mem_divisors c.1.property
  have hz := no_source hn (Nat.pos_of_mem_divisors c.1.property).ne'
    ((hc.of_dvd_left hdiv).of_dvd_right (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hdiv)))
  have : Nonempty (Choices c.1.val (k / c.1.val)) := ⟨c.2⟩
  exact Nat.card_pos.ne' ((choices_card _ _).trans hz)

lemma cyclic_rep (hs : Squarefree k) (hc : Nat.Coprime k k.totient)
    (x : Types k) : IsCyclic (Rep x) :=
  cyclic_of_totient (by unfold Rep; rwa [card_carrier]) (by unfold Rep; rwa [card_carrier])

def cyclicClassify (hs : Squarefree k) (hc : Nat.Coprime k k.totient) :
    Codes k ≃ Types k := by
  have : NeZero k := ⟨hs.ne_zero⟩
  let x := classOf (Multiplicative (ZMod k)) (i := k) (by
    change Nat.card (ZMod k) = k
    exact Nat.card_zmod _)
  have hc1 (u : ℕ) : Nat.card (Choices 1 u) = 1 := by rw [choices_card]; simp [H]
  let t : ↥k.divisors := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hs.ne_zero⟩⟩
  let c : Codes k := ⟨t, (Nat.card_eq_one_iff_unique.mp (hc1 (k / 1))).2.some⟩
  refine ⟨fun _ => x, fun _ => c, ?_, ?_⟩
  · intro a
    have h : c.1 = a.1 := Subtype.ext ((code_one hc c).trans (code_one hc a).symm)
    have hu : Subsingleton (Choices c.1.val (k / c.1.val)) :=
      (Nat.card_eq_one_iff_unique.mp (hc1 (k / 1))).1
    exact Sigma.ext h (by cases a with | mk t' v =>
      change c.1 = t' at h
      subst t'
      exact heq_of_eq (Subsingleton.elim _ _))
  · intro y
    have := cyclic_rep hs hc x
    have := cyclic_rep hs hc y
    exact (rep_eq x y).mpr ⟨mulEquivOfCyclicCardEq (by unfold Rep; rw [card_carrier, card_carrier])⟩

def cyclicData (hs : Squarefree k) (hc : Nat.Coprime k k.totient) : OddData k := by
  let e := cyclicClassify hs hc
  let α (c : Codes k) : MulAut (Rep (e c)) ≃* X (k / c.1.val) := by
    have := cyclic_rep hs hc (e c)
    have h : k / c.1.val = Nat.card (Rep (e c)) := by
      rw [code_one hc c, Nat.div_one]
      exact (card_carrier _).symm
    rw [h]
    exact IsCyclic.mulAutMulEquiv _
  refine ⟨e, fun c => (α c).toMonoidHom, ?_, ?_, fun c => (α c).symm.toMonoidHom,
    fun c y => (α c).apply_symm_apply y⟩
  · intro c
    rw [MonoidHom.ker_eq_bot _ (α c).injective]
    infer_instance
  · intro c
    rw [MonoidHom.ker_eq_bot _ (α c).injective, Subgroup.card_bot]
    exact one_dvd _

/-- Ohne Strukturhypothese, insbesondere für m = 1, Primzahlen und m = 15. -/
theorem hoelder_cyclic (n : ℕ) (P : Prop → Prop) (hm : Odd m) (hs : Squarefree m)
    (hc : Nat.Coprime m m.totient) :
    count (2 ^ n * m) P = formula m (W P n) := by
  apply hoelder n P hm hs
  intro d
  have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.property)
  exact cyclicData (hs.squarefree_of_dvd hd) (coprime_phi_dvd hc hd)

end Hoelder
