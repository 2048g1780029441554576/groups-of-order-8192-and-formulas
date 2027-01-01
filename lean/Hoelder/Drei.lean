import Hoelder.Bilder
import Hoelder.Folgen

noncomputable section
namespace Hoelder
open Gruppen2048
attribute [local instance] restFintype

lemma weight_trivial (P : Prop → Prop) (n d : ℕ) :
    W P n d 1 = Nat.card (Rest n d P) := by
  unfold W
  have he (l : Rest n d P) : Nat.card (Quotient (sourceRel (Rep l.val) (X 1))) = 1 := by
    have : Nonempty (Quotient (sourceRel (Rep l.val) (X 1))) := ⟨Quotient.mk _ 1⟩
    have : Subsingleton (Rep l.val →* X 1) := ⟨fun _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  simp [he, Nat.card_eq_fintype_card]

lemma rest_two (n : ℕ) : Nat.card (Rest n 1 (fun _ => True)) = numberOfGroups (2 ^ n) := by
  have h (x : Types (2 ^ n * 1)) : OddFree (Rep x) ∧ True := by
    refine ⟨?_, trivial⟩
    intro B _ hb
    have hd := B.card_subgroup_dvd_card
    unfold Rep at hd
    rw [card_carrier] at hd
    have hd := hd.trans (mul_one _).dvd
    exact B.eq_bot_of_card_eq (((Nat.coprime_two_right.mpr hb).pow_right n).eq_one_of_dvd hd)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), mul_one]
  rfl

lemma epi_trivial (P : Prop → Prop) (n d : ℕ) {Y : Type} [Group Y] [Subsingleton Y] :
    E P n d Y = Nat.card (Rest n d P) := by
  have he (l : Rest n d P) : Nat.card (Quotient (epiRel (Rep l.val) Y)) = 1 := by
    have : Nonempty (Quotient (epiRel (Rep l.val) Y)) :=
      ⟨Quotient.mk _ ⟨1, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩
    have : Subsingleton (Rep l.val →* Y) := ⟨fun _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  unfold E
  simp [he, Nat.card_eq_fintype_card]

theorem weight_three (P : Prop → Prop) (n d : ℕ) :
    W P n d 3 = Nat.card (Rest n d P) + E P n d (X 3) := by
  classical
  have hc : Nat.card (X 3) = 2 := by rw [Nat.card_units, Nat.card_zmod]
  have hb : (⊥ : Subgroup (X 3)) ≠ ⊤ := by
    intro e
    have h := Subgroup.card_eq_one.mpr e.symm
    rw [Subgroup.card_top, hc] at h
    contradiction
  have hall : (Finset.univ : Finset (Subgroup (X 3))) = {⊥, ⊤} := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hd := B.card_subgroup_dvd_card
    rw [hc, Nat.dvd_prime Nat.prime_two] at hd
    exact hd.imp B.eq_bot_of_card_eq fun h => B.eq_top_of_card_eq (h.trans hc.symm)
  rw [weight_images, hall, Finset.sum_pair hb, epi_trivial, epi_congr Subgroup.topEquiv]

/-- Index-zwei-Markierungen als Epimorphismen in die Einheiten modulo drei. -/
def marks (n : ℕ) := E (fun _ => True) n 1 (X 3)
def active (n : ℕ) := Nat.card (Rest n 3 (fun _ => True))

theorem three_sum (n : ℕ) : numberOfGroups (2 ^ n * 3) =
    numberOfGroups (2 ^ n) + marks n + active n := by
  rw [prime_sum Nat.prime_three (Nat.odd_iff.mpr rfl)]
  unfold allW
  rw [weight_three, rest_two, weight_trivial]
  rfl

theorem free_prime_iff {p n : ℕ} (hp : p.Prime) (ho : Odd p) {G : Type} [Group G]
    (hG : Nat.card G = 2 ^ n * p) :
    OddFree G ↔ ¬ ∃ B : Subgroup G, B.Normal ∧ Nat.card B = p := by
  constructor
  · rintro hf ⟨B,hB,h⟩
    exact hp.ne_one (h.symm.trans (Subgroup.card_eq_one.mpr (hf B hB (h.symm ▸ ho))))
  · intro hn B hB hb
    have hd := B.card_subgroup_dvd_card
    rw [hG] at hd
    exact B.eq_bot_of_card_eq ((Nat.dvd_prime hp).mp
      (((Nat.coprime_two_right.mpr hb).pow_right n).dvd_of_dvd_mul_left hd) |>.resolve_right
        (fun h => hn ⟨B, hB, h⟩))

def normalTwo {n : ℕ} (l : Rest n 3 (fun _ => True)) :=
  ∃ B : Subgroup (Rep l.val), B.Normal ∧ Nat.card B = 2 ^ n

def H0 (n : ℕ) := Nat.card {l : Rest n 3 (fun _ => True) // normalTwo l}
def H1 (n : ℕ) := Nat.card {l : Rest n 3 (fun _ => True) // ¬ normalTwo l}

/-- Im aktiven Teil unterscheiden wir nach Normalität einer Sylow-2-Gruppe.
Die Definition des zweiten Teils verlangt keine Vorauswahl eines Quotienten. -/
theorem four_terms (n : ℕ) : numberOfGroups (2 ^ n * 3) =
    numberOfGroups (2 ^ n) + marks n + (H0 n + H1 n) := by
  classical
  rw [three_sum, active, ← Nat.card_congr (Equiv.sumCompl (normalTwo (n := n))), Nat.card_sum]
  rfl

end Hoelder
