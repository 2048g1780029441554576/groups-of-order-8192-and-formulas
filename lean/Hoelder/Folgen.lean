import Hoelder.Zyklisch

noncomputable section
namespace Hoelder
open Gruppen2048

abbrev allW := W (fun _ => True)

/-- Bei fehlenden Quellen verschwindet die innere Summe bis auf t=1. -/
theorem sum_cyclic {m : ℕ} (hm : Odd m) (hs : Squarefree m) (hc : Nat.Coprime m m.totient)
    (n : ℕ) (P : Prop → Prop) :
    count (2 ^ n * m) P = ∑ d ∈ m.divisors, W P n d (m / d) := by
  rw [hoelder_cyclic n P hm hs hc, formula]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hc' := coprime_phi_dvd hc hd'
  rw [Finset.sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr
    (ne_zero_of_dvd_ne_zero hs.ne_zero hd'))]
  · simp [H]
  · intro t ht ht1
    have ht' := Nat.dvd_of_mem_divisors ht
    rw [no_source ht1 (Nat.pos_of_mem_divisors ht).ne'
      ((hc'.of_dvd_left ht').of_dvd_right (Nat.totient_dvd_of_dvd
        (Nat.div_dvd_of_dvd ht'))), zero_mul]

theorem prime_sum {p : ℕ} (hp : p.Prime) (ho : Odd p) (n : ℕ) :
    numberOfGroups (2 ^ n * p) = allW n 1 p + allW n p 1 := by
  have hc : Nat.Coprime p p.totient := by
    rw [Nat.totient_prime hp, Nat.coprime_self_sub_right hp.one_lt.le]
    exact Nat.coprime_one_right _
  rw [← count_all, sum_cyclic ho (Nat.prime_iff.mp hp).squarefree hc, hp.divisors,
      Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton, Nat.div_one,
      Nat.div_self hp.pos]

end Hoelder
