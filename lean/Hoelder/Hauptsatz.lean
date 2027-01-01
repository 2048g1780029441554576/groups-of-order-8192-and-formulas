import Hoelder.Strukturdaten

/-! Die Hölder-Formel. Alle Strukturvoraussetzungen werden hier bewiesen.
Der Filter P entscheidet allein über die Auflösbarkeit. -/
noncomputable section
namespace Hoelder
open Gruppen2048

variable {m : ℕ}

def divisorData (hs : Squarefree m) (d : ↥m.divisors) : OddData (m / d.val) :=
  squarefreeData (div_square hs d)

/-- Die klassische Formel, auch bei geradem quadratfreiem m. -/
theorem squarefree_count (hs : Squarefree m) :
    numberOfGroups m = ∑ t ∈ m.divisors, H t (m/t) := by
  classical
  let _ : ∀ t : ↥m.divisors, Fintype (Choices t.val (m / t.val)) := fun _ => Fintype.ofFinite _
  unfold numberOfGroups
  rw [← Nat.card_congr (squarefreeClassify hs), Codes, Nat.card_sigma,
    ← Finset.sum_coe_sort m.divisors (fun t => H t (m/t))]
  exact Finset.sum_congr rfl fun _ _ => choices_card _ _

/-- Hauptsatz für alle n und jeden Auflösbarkeitsfilter. -/
theorem hoelder_complete (n : ℕ) (P : Prop → Prop) (hm : Odd m) (hs : Squarefree m) :
    count (2 ^ n * m) P = formula m (W P n) :=
  hoelder n P hm hs (divisorData hs)

/-- Alle Gruppen, ohne zusätzliche Annahmen an den ungeraden Teil. -/
theorem hoelder_groups (n : ℕ) (hm : Odd m) (hs : Squarefree m) :
    numberOfGroups (2 ^ n * m) =
      ∑ d ∈ m.divisors, ∑ t ∈ (m/d).divisors,
        H t (m/d/t) * W (fun _ => True) n d (m/d/t) :=
  hoelder_all n hm hs (divisorData hs)

theorem hoelder_solvable (n : ℕ) (hm : Odd m) (hs : Squarefree m) :
    count (2 ^ n * m) id = formula m (W id n) :=
  hoelder_complete n id hm hs

theorem hoelder_nonsolvable (n : ℕ) (hm : Odd m) (hs : Squarefree m) :
    count (2 ^ n * m) Not = formula m (W Not n) :=
  hoelder_complete n Not hm hs

theorem split_count (N : ℕ) :
    numberOfGroups N = count N id + count N Not := by
  classical
  unfold numberOfGroups count Part
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun a : Types N => Group.IsSolvable (Rep a))).symm

/-- Nur bei positivem Geradenfaktor muss eine Tabellenzeile nachgewiesen sein. -/
theorem hoelder_table (n : ℕ) (P : Prop → Prop) (hm : Odd m) (hs : Squarefree m)
    (w : ℕ → ℕ → ℕ)
    (rows : ∀ d ∈ m.divisors, ∀ t ∈ (m / d).divisors, H t (m/d/t) ≠ 0 →
      W P n d (m/d/t) = w d (m/d/t)) :
    count (2 ^ n * m) P = formula m w := by
  rw [hoelder_complete n P hm hs]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : H t (m/d/t) = 0
  · rw [h, zero_mul, zero_mul]
  · rw [rows d hd t ht h]

end Hoelder
