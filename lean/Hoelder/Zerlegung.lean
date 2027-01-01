import Hoelder.Produkt
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Divisors

namespace Hoelder
open SemidirectProduct

lemma coprime_split {n m d : ℕ} (hm : Odd m) (hs : Squarefree m) (hd : d ∣ m) :
    Nat.Coprime (m / d) (2 ^ n * d) := by
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_two_right.mpr (odd_dvd hm (Nat.div_dvd_of_dvd hd))).pow_right _
  · apply Nat.coprime_iff_isRelPrime.mpr
    apply IsRelPrime.of_squarefree_mul
    rwa [Nat.div_mul_cancel hd]

variable {G : Type} [Group G] [Finite G]

lemma maximal_odd (G : Type) [Group G] [Finite G] :
    ∃ K : Subgroup G, K.Normal ∧ Odd (Nat.card K) ∧
      ∀ B : Subgroup G, B.Normal → Odd (Nat.card B) → Nat.card B ≤ Nat.card K := by
  classical
  let s := {B : Subgroup G | B.Normal ∧ Odd (Nat.card B)}
  let t := s.toFinite.toFinset
  have ht (B : Subgroup G) : B ∈ t ↔ B.Normal ∧ Odd (Nat.card B) := Set.Finite.mem_toFinset _
  have hn : t.Nonempty := ⟨⊥, (ht _).mpr ⟨inferInstance, by rw [Subgroup.card_bot]; exact odd_one⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image t (fun B => Nat.card B) hn
  exact ⟨K, ((ht _).mp hK).1, ((ht _).mp hK).2,
    fun B hB hb => hmax B ((ht _).mpr ⟨hB, hb⟩)⟩

lemma free_of_maximal {K L : Subgroup G} (hk : Odd (Nat.card K))
    (hmax : ∀ B : Subgroup G, B.Normal → Odd (Nat.card B) → Nat.card B ≤ Nat.card K)
    (hsize : Nat.card K * Nat.card L = Nat.card G)
    (p : G →* L) (hp : Function.Surjective p) : OddFree L := by
  intro B hB hb
  have he : Nat.card (B.comap p) = Nat.card K * Nat.card B := by
    apply Nat.eq_of_mul_eq_mul_right B.index_pos
    rw [mul_assoc, B.card_mul_index, hsize, ← B.index_comap_of_surjective hp,
      Subgroup.card_mul_index]
  have h := hmax (B.comap p) (hB.comap p) (he.symm ▸ hk.mul hb)
  rw [he] at h
  have hle : Nat.card B ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using h : Nat.card K * Nat.card B ≤
      Nat.card K * 1) Nat.card_pos
  exact B.eq_bot_of_card_eq (le_antisymm hle Nat.card_pos)

/-- Es genügt, einen normalen ungeraden Teiler maximaler Ordnung zu wählen.
Eine vorherige Konstruktion des ungeraden Radikals ist unnötig. -/
theorem decompose {n m : ℕ} (hm : Odd m) (hs : Squarefree m) (hG : Nat.card G = 2 ^ n * m) :
    ∃ (d : ↥m.divisors) (K L : Subgroup G), Nat.card K = m / d.val ∧
      Nat.card L = 2 ^ n * d.val ∧ OddFree L ∧
      ∃ f : L →* MulAut K, Nonempty (K ⋊[f] L ≃* G) := by
  obtain ⟨K, hK, hk, hmax⟩ := maximal_odd G
  have hm0 : m ≠ 0 := by obtain ⟨j, hj⟩ := hm; omega
  have hdiv : Nat.card K ∣ m := by
    have hh := K.card_subgroup_dvd_card
    rw [hG] at hh
    exact ((Nat.coprime_two_right.mpr hk).pow_right n).dvd_of_dvd_mul_left hh
  let d : ↥m.divisors := ⟨m / Nat.card K, Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd hdiv, hm0⟩⟩
  have hkd : Nat.card K = m / d.val := (Nat.div_div_self hdiv hm0).symm
  have hi : K.index = 2 ^ n * d.val := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [K.card_mul_index, hG, mul_left_comm, hkd, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.property)]
  have hc : Nat.Coprime (Nat.card K) K.index := by
    rw [hi, hkd]
    exact coprime_split hm hs (Nat.dvd_of_mem_divisors d.property)
  obtain ⟨L, hL⟩ := Subgroup.exists_right_complement'_of_coprime hc
  let e := mulEquivSubgroup hL
  have hl : Nat.card L = K.index := hL.symm.index_eq_card.symm
  refine ⟨d, K, L, hkd, hl.trans hi, ?_, _, ⟨e⟩⟩
  exact free_of_maximal hk hmax hL.card_mul_card (rightHom.comp e.symm.toMonoidHom)
    (rightHom_surjective.comp e.symm.surjective)

lemma sylow_card {p : ℕ} [hp : Fact p.Prime] (hs : Squarefree (Nat.card G))
    (hd : p ∣ Nat.card G) (P : Sylow p G) : Nat.card P = p := by
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hlow := P.dvd_card_of_dvd_card hd
  have hpos : k ≠ 0 := by
    intro he
    rw [hk, he, pow_zero] at hlow
    exact hp.out.ne_one (Nat.eq_one_of_dvd_one hlow)
  have hlt : k < 2 := by
    by_contra! hge
    have hd : p * p ∣ Nat.card G := by
      apply dvd_trans _ P.toSubgroup.card_subgroup_dvd_card
      rw [hk, ← pow_two]
      exact Nat.pow_dvd_pow p hge
    exact hp.out.ne_one (Nat.isUnit_iff.mp (hs p hd))
  rw [hk, show k = 1 by omega, pow_one]

/-- Burnside-Transfer für den kleinsten Primteiler, dann Induktion.
Auch für gerade quadratfreie Ordnungen. -/
theorem squarefree_solvable (hs : Squarefree (Nat.card G)) : Group.IsSolvable G := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases h1 : Nat.card G = 1
    · have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
      exact Group.isSolvable_of_comm (fun _ _ => Subsingleton.elim _ _)
    let p := (Nat.card G).minFac
    have hp : Fact p.Prime := ⟨Nat.minFac_prime h1⟩
    let P : Sylow p G := Classical.arbitrary _
    have hP := sylow_card hs (Nat.minFac_dvd _) P
    have cyc : IsCyclic P := isCyclic_of_prime_card hP
    let T := MonoidHom.transferSylow P (cyc.normalizer_le_centralizer rfl)
    have hsize : Nat.card T.ker * Nat.card P = Nat.card G :=
      (cyc.isComplement' rfl).card_mul_card
    have hlt : Nat.card T.ker < n := by
      rw [← h, ← hsize, hP]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt
    have hsol : Group.IsSolvable T.ker :=
      ih _ hlt (hs.squarefree_of_dvd T.ker.card_subgroup_dvd_card) rfl
    have hcyc : Group.IsSolvable P := Group.isSolvable_of_comm
      (fun x y => IsCyclic.commGroup.mul_comm x y)
    exact Group.isSolvable_of_ker_le_range T.ker.subtype T (by rw [Subgroup.range_subtype])

end Hoelder
