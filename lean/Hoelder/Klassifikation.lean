import Hoelder.Modelle

/-! Die Größe des zyklischen Kerns ist intrinsisch. Bei festem t bleiben
die konkreten Untergruppen der Einheiten als vollständige Invariante. -/
noncomputable section
namespace Hoelder
open Gruppen2048

variable {k : ℕ}

lemma div_square (hs : Squarefree k) (t : ↥k.divisors) : Squarefree (k / t.val) :=
  hs.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors t.property))

/-- Die Zuordnung ist bei festem t frei wählbar. Beide Seiten wurden
unabhängig gezählt, einschließlich der leeren Fälle. -/
def choicesEquiv (hs : Squarefree k) (t : ↥k.divisors) :
    Choices t.val (k / t.val) ≃ Images (X (k / t.val)) t.val := by
  have hu := div_square hs t
  have : NeZero (k / t.val) := ⟨hu.ne_zero⟩
  apply Classical.choice
  apply Finite.card_eq.mp
  rw [choices_card, images_card (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors t.property)) hu]

abbrev chosen (hs : Squarefree k) (c : Codes k) := (choicesEquiv hs c.1 c.2).val

lemma chosen_card (hs : Squarefree k) (c : Codes k) : Nat.card (Model (chosen hs c)) = k := by
  rw [model_card, show Nat.card (chosen hs c) = c.1.val from (choicesEquiv hs c.1 c.2).property,
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors c.1.property)]

lemma chosen_faith (hs : Squarefree k) (c : Codes k) : Faith (act (chosen hs c)) :=
  model_faith _ (by rwa [chosen_card])

def modelClass (hs : Squarefree k) (c : Codes k) : Types k := by
  have : NeZero (k / c.1.val) := ⟨(div_square hs c.1).ne_zero⟩
  exact classOf (Model (chosen hs c)) (chosen_card hs c)

theorem model_rep (hs : Squarefree k) (c : Codes k) :
    Nonempty (Rep (modelClass hs c) ≃* Model (chosen hs c)) := by
  have : NeZero (k / c.1.val) := ⟨(div_square hs c.1).ne_zero⟩
  exact classOf_iso _ (chosen_card hs c)

theorem model_injective (hs : Squarefree k) : Function.Injective (modelClass hs) := by
  intro c d h
  obtain ⟨j⟩ := (rep_eq _ _).mp h
  obtain ⟨x⟩ := model_rep hs c
  obtain ⟨y⟩ := model_rep hs d
  let e := (x.symm.trans j).trans y
  have he := Nat.card_congr (leftIso (chosen_faith hs c) (chosen_faith hs d) e).toEquiv
  rw [cyc_card, cyc_card] at he
  have ht : c.1 = d.1 := by
    apply Subtype.ext
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors c.1.property) hs.ne_zero, he,
      Nat.div_div_self (Nat.dvd_of_mem_divisors d.1.property) hs.ne_zero]
  obtain ⟨t,a⟩ := c
  obtain ⟨s,b⟩ := d
  change t = s at ht
  subst s
  have hb : a = b := (choicesEquiv hs t).injective (Subtype.ext
    (model_unique _ _ (chosen_faith hs ⟨t,a⟩).square e))
  rw [hb]

theorem model_surjective (hs : Squarefree k) : Function.Surjective (modelClass hs) := by
  intro x
  obtain ⟨t,B,⟨e⟩⟩ := model_exists (G := Rep x) hs (card_carrier _)
  obtain ⟨a,rfl⟩ := (choicesEquiv hs t).surjective B
  obtain ⟨j⟩ := model_rep hs ⟨t,a⟩
  exact ⟨⟨t,a⟩, (rep_eq _ _).mpr ⟨j.trans e.symm⟩⟩

def squarefreeClassify (hs : Squarefree k) : Codes k ≃ Types k :=
  Equiv.ofBijective (modelClass hs) ⟨model_injective hs, model_surjective hs⟩

end Hoelder
