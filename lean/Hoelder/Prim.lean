import Hoelder.Drei
import Mathlib.RingTheory.IntegralDomain

/-! Die Zielgruppe bleibt beschriftet. Der Koeffizient für ein festes j
ist für alle ungeraden Primzahlen derselbe. -/
noncomputable section
namespace Hoelder
open Gruppen2048
attribute [local instance] restFintype

lemma epi_dvd {P : Prop → Prop} {n d : ℕ} {Y : Type} [Group Y] (he : E P n d Y ≠ 0) :
    Nat.card Y ∣ 2 ^ n * d := by
  by_contra hn
  apply he
  apply Finset.sum_eq_zero
  intro l _
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun a => hn ((Subgroup.card_dvd_of_surjective a.out.property).trans
    (show Nat.card (Rep l.val) = 2 ^ n * d from card_carrier _).dvd)⟩

lemma subgroup_card_exists (A : Type) [Group A] [Finite A] [IsCyclic A]
    {k : ℕ} (h : k ∣ Nat.card A) : ∃ U : Subgroup A, Nat.card U = k := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  rw [← hx] at h
  exact ⟨Subgroup.zpowers (x ^ (orderOf x / k)), (Nat.card_zpowers _).trans
    (orderOf_pow_orderOf_div (hx.trans_ne Nat.card_pos.ne') h)⟩

abbrev Cyc (k : ℕ) := Multiplicative (ZMod k)

theorem weight_prime {p : ℕ} (hp : Nat.Prime p) (P : Prop → Prop) (n d : ℕ) :
    W P n d p = ∑ k ∈ (p - 1).divisors with k ∣ 2 ^ n * d, E P n d (Cyc k) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (Subgroup (X p))
  have hc : Nat.card (X p) = p - 1 := by rw [Nat.card_units, Nat.card_zmod]
  rw [weight_images, ← Finset.sum_filter_of_ne (p := fun H : Subgroup (X p) =>
    Nat.card H ∣ 2 ^ n * d) (fun _ _ h => epi_dvd h)]
  refine Finset.sum_bij (fun H _ => Nat.card H) ?_ ?_ ?_ ?_
  · intro H hh
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨H.card_subgroup_dvd_card.trans hc.dvd, Nat.sub_pos_of_lt hp.one_lt |>.ne'⟩,
      (Finset.mem_filter.mp hh).2⟩
  · intro H _ K _ h
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr h
  · intro k hk
    obtain ⟨hd, hk'⟩ := Finset.mem_filter.mp hk
    obtain ⟨H, hH⟩ := subgroup_card_exists (X p) ((Nat.dvd_of_mem_divisors hd).trans hc.symm.dvd)
    exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH.symm ▸ hk'⟩, hH⟩
  · intro H _
    apply epi_congr
    apply mulEquivOfCyclicCardEq
    exact (Nat.card_zmod _).symm

def coefficient (n j : ℕ) := E (fun _ => True) n 1 (Cyc (2 ^ j))

theorem prime_normal {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    allW n 1 p = ∑ j ∈ Finset.range (n+1) with 2 ^ j ∣ p - 1, coefficient n j := by
  rw [allW, weight_prime hp, mul_one]
  symm
  refine Finset.sum_bij (fun j _ => 2 ^ j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hl, hd⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hd, (Nat.sub_pos_of_lt hp.one_lt).ne'⟩,
      Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ (Finset.mem_range.mp hl))⟩
  · exact fun _ _ _ _ he => Nat.pow_right_injective (by decide : 2 ≤ 2) he
  · intro k hk
    obtain ⟨hd, hk'⟩ := Finset.mem_filter.mp hk
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Nat.dvd_of_mem_divisors hd⟩, rfl⟩

theorem prime_parts {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (n : ℕ) :
    numberOfGroups (2 ^ n * p) =
      (∑ j ∈ Finset.range (n+1) with 2 ^ j ∣ p - 1, coefficient n j) +
      Nat.card (Rest n p (fun _ => True)) := by
  rw [prime_sum hp ho, prime_normal hp, allW, weight_trivial]

end Hoelder
