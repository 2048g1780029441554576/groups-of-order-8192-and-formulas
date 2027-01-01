import Hoelder.Typen
import Hoelder.Linien

/-! Die Hölder-Summe für beliebiges n und ungerades quadratfreies m. -/
noncomputable section
namespace Hoelder
open Gruppen2048

abbrev X (u : ℕ) := (ZMod u)ˣ
abbrev Codes (k : ℕ) := Σ t : ↥k.divisors, Choices t.val (k / t.val)

/-- Diese Daten beziehen sich allein auf die ungerade Ordnung k.
Keine Annahme über Gruppen mit geradem Anteil oder Werte von W. -/
structure OddData (k : ℕ) where
  classify : Codes k ≃ Types k
  π : ∀ c : Codes k, MulAut (Rep (classify c)) →* X (k / c.1.val)
  abelian : ∀ c, IsMulCommutative (π c).ker
  divides : ∀ c, Nat.card (π c).ker ∣ k
  sectionHom : ∀ c, X (k / c.1.val) →* MulAut (Rep (classify c))
  splits : ∀ c y, π c (sectionHom c y) = y

local instance restFintype (n d : ℕ) (P : Prop → Prop) : Fintype (Rest n d P) :=
  Fintype.ofFinite _

/-- Homomorphismen in ein festes Ziel, modulo Automorphismen der Quelle. -/
def W (P : Prop → Prop) (n d u : ℕ) :=
  ∑ l : Rest n d P, Nat.card (Quotient (sourceRel (Rep l.val) (X u)))

/-- Geordnete Zerlegungen d t u = m. -/
def formula (m : ℕ) (w : ℕ → ℕ → ℕ) :=
  ∑ d ∈ m.divisors, ∑ t ∈ (m / d).divisors,
    H t (m / d / t) * w d (m / d / t)

variable {m n d k : ℕ} {P : Prop → Prop}

theorem weight_one (D : OddData k) (c : Codes k) (l : Rest n d P)
    (hk : Odd k) (hc : Nat.Coprime k (2 ^ n * d)) :
    Nat.card (Quotient (isoRel (Rep (D.classify c)) (Rep l.val))) =
    Nat.card (Quotient (sourceRel (Rep l.val) (X (k / c.1.val)))) := by
  have ha := D.abelian c
  have hi := hc.of_dvd_left (D.divides c)
  have he : Nat.card (Rep l.val) = 2 ^ n * d := card_carrier _
  have he' : Nat.card (Rep (D.classify c)) = k := card_carrier _
  rw [← he] at hi hc
  rw [← he'] at hk hc
  apply Nat.card_congr
  refine Quotient.congr (Equiv.refl _) (rb := actionRel _ _) ?_ |>.trans
    (projectEquiv (D.π c) hi (D.sectionHom c) (D.splits c))
  intro f g
  exact (product_iff (D.π c) hk l.property.1 hc hi).trans (project_iff (D.π c) hi f g).symm

theorem weight_d (D : OddData k) (P : Prop → Prop)
    (hk : Odd k) (hc : Nat.Coprime k (2 ^ n * d)) :
    Nat.card (Σ a : Types k, Σ l : Rest n d P, Quotient (isoRel (Rep a) (Rep l.val))) =
    ∑ t ∈ k.divisors, H t (k / t) * W P n d (k / t) := by
  classical
  let _ := Fintype.ofFinite (Types k)
  let _ : ∀ t : ↥k.divisors, Fintype (Choices t.val (k / t.val)) := fun _ => Fintype.ofFinite _
  rw [Nat.card_sigma, ← Equiv.sum_comp D.classify]
  unfold Codes
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort k.divisors (fun t => H t (k / t) * W P n d (k / t))]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∑ _ : Choices t.val (k / t.val), W P n d (k / t.val) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Nat.card_sigma]
      exact Finset.sum_congr rfl fun l _ => weight_one D ⟨t,c⟩ l hk hc
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        choices_card]

/-- Hauptsatz A, mit offengelegter Klassifikation des ungeraden Teils.
Setze P = id für auflösbar und P = Not für nicht auflösbar. -/
theorem hoelder (n : ℕ) (P : Prop → Prop) (hm : Odd m) (hs : Squarefree m)
    (D : ∀ d : ↥m.divisors, OddData (m / d.val)) :
    count (2 ^ n * m) P = formula m (W P n) := by
  unfold count formula
  rw [← Nat.card_congr (decompositionEquiv n P hm hs)]
  unfold Data
  rw [Nat.card_sigma, ← Finset.sum_coe_sort m.divisors
    (fun d => ∑ t ∈ (m / d).divisors, H t (m / d / t) * W P n d (m / d / t))]
  apply Finset.sum_congr rfl
  intro d _
  have hd := Nat.dvd_of_mem_divisors d.property
  exact weight_d (D d) P (odd_dvd hm (Nat.div_dvd_of_dvd hd)) (coprime_split hm hs hd)

theorem hoelder_all (n : ℕ) (hm : Odd m) (hs : Squarefree m)
    (D : ∀ d : ↥m.divisors, OddData (m / d.val)) :
    numberOfGroups (2 ^ n * m) = formula m (W (fun _ => True) n) :=
  (count_all _).symm.trans (hoelder n _ hm hs D)

end Hoelder
