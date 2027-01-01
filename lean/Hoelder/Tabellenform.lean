import Hoelder.Hauptsatz

/-! Anschluss an die Tabelle von Epimorphismen zu einem festen Bild.
Die Einträge werden nur für mögliche Bilder abgefragt. -/
noncomputable section
namespace Hoelder
open Gruppen2048

abbrev ImageTable := (d u : ℕ) → Subgroup (X u) → ℕ

def imageSum (n : ℕ) (e : ImageTable) (d u : ℕ) : ℕ := by
  classical
  by_cases hu : u = 0
  · exact 0
  · have : NeZero u := ⟨hu⟩
    let _ := Fintype.ofFinite (Subgroup (X u))
    exact ∑ B : Subgroup (X u) with Nat.card (B : Subgroup (X u)) ∣ 2 ^ n * d, e d u B

theorem imageSum_eq {P : Prop → Prop} {n d u : ℕ} (hu : u ≠ 0) (e : ImageTable)
    (rows : ∀ B : Subgroup (X u), Nat.card B ∣ 2 ^ n * d → E P n d B = e d u B) :
    W P n d u = imageSum n e d u := by
  classical
  have : NeZero u := ⟨hu⟩
  let _ := Fintype.ofFinite (Subgroup (X u))
  rw [weight_images, ← Finset.sum_filter_of_ne (p := fun B : Subgroup (X u) =>
    Nat.card B ∣ 2 ^ n * d) (fun _ _ h => epi_dvd h)]
  unfold imageSum
  split
  · contradiction
  · exact Finset.sum_congr rfl fun B h => rows B (Finset.mem_filter.mp h).2

/-- Als einzige zusätzliche Voraussetzung bleiben die E-Werte bei
festem Ziel. Die Existenz und Eindeutigkeit der Modelle ist bewiesen. -/
theorem hoelder_images (n : ℕ) (P : Prop → Prop) {m : ℕ} (hm : Odd m) (hs : Squarefree m)
    (e : ImageTable)
    (rows : ∀ d ∈ m.divisors, ∀ t ∈ (m/d).divisors, H t (m/d/t) ≠ 0 →
      ∀ B : Subgroup (X (m/d/t)), Nat.card B ∣ 2 ^ n * d →
        E P n d B = e d (m/d/t) B) :
    count (2 ^ n * m) P = formula m (imageSum n e) := by
  apply hoelder_table n P hm hs
  intro d hd t ht hh
  have hdiv := (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht)).trans
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  exact imageSum_eq (ne_zero_of_dvd_ne_zero hs.ne_zero hdiv) e (rows d hd t ht hh)

/-- Ohne jede Tabellenhypothese, mit E als mathematisch definiertem Gewicht. -/
theorem hoelder_by_epi (n : ℕ) (P : Prop → Prop) {m : ℕ} (hm : Odd m) (hs : Squarefree m) :
    count (2 ^ n * m) P = formula m (imageSum n (fun d _ B => E P n d B)) :=
  hoelder_images n P hm hs _ (fun _ _ _ _ _ _ _ => rfl)

end Hoelder
