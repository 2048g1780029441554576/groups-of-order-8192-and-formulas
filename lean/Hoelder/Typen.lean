import Gruppen2048.Types
import Hoelder.Zerlegung

/-! Echte Isomorphietypen und disjunkte Zerlegung nach K und L.
P ist ein Filter für die Auflösbarkeit, z.B. id, Not oder fun _ => True. -/
noncomputable section
namespace Hoelder
open Gruppen2048 SemidirectProduct

abbrev Rep {N : ℕ} (a : Types N) := Carrier a.out

abbrev Part (N : ℕ) (P : Prop → Prop) := {a : Types N // P (Group.IsSolvable (Rep a))}
abbrev Rest (n d : ℕ) (P : Prop → Prop) := {a : Types (2 ^ n * d) //
  OddFree (Rep a) ∧ P (Group.IsSolvable (Rep a))}

def count (N : ℕ) (P : Prop → Prop) := Nat.card (Part N P)

theorem count_all (N : ℕ) : count N (fun _ => True) = numberOfGroups N :=
  Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

variable {i j n m : ℕ} {P : Prop → Prop}

theorem rep_eq (a b : Types i) : a = b ↔ Nonempty (Rep a ≃* Rep b) := by
  rw [← isoType_eq_iff]
  exact (congrArg₂ Eq a.out_eq b.out_eq).symm.to_iff

def classOf (G : Type) [Group G] [Finite G] (hG : Nat.card G = i) : Types i :=
  isoType (Classical.choose (represented G hG))

theorem classOf_iso (G : Type) [Group G] [Finite G] (hG : Nat.card G = i) :
    Nonempty (Rep (classOf G hG) ≃* G) := by
  obtain ⟨e⟩ := Classical.choose_spec (represented G hG)
  obtain ⟨a⟩ := (isoType_eq_iff _ _).mp (Quotient.out_eq (classOf G hG))
  exact ⟨a.trans e⟩

def isoRel (K L : Type) [Group K] [Group L] : Setoid (L →* MulAut K) where
  r f g := Nonempty (K ⋊[f] L ≃* K ⋊[g] L)
  iseqv := {
    refl := fun _ => ⟨MulEquiv.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

instance homFinite {K L : Type} [Group K] [Group L] [Finite K] [Finite L] :
    Finite (L →* K) := Finite.of_injective (fun f : L →* K => (f : L → K)) DFunLike.coe_injective

instance productFinite {K L : Type} [Group K] [Group L] [Finite K] [Finite L]
    (f : L →* MulAut K) : Finite (K ⋊[f] L) := Finite.of_equiv _ equivProd.symm

abbrev Data (n m : ℕ) (P : Prop → Prop) :=
  Σ d : ↥m.divisors, Σ k : Types (m / d.val), Σ l : Rest n d.val P,
    Quotient (isoRel (Rep k) (Rep l.val))

def result (hs : Squarefree m) (d : ↥m.divisors) (k : Types (m / d.val))
    (l : Rest n d.val P) (f : Rep l.val →* MulAut (Rep k)) : Part (2 ^ n * m) P := by
  let G := Rep k ⋊[f] Rep l.val
  have hd := Nat.dvd_of_mem_divisors d.property
  have hG : Nat.card G = 2 ^ n * m := by
    unfold G Rep
    rw [SemidirectProduct.card, card_carrier, card_carrier, mul_left_comm, Nat.div_mul_cancel hd]
  refine ⟨classOf G hG, ?_⟩
  obtain ⟨e⟩ := classOf_iso G hG
  have : Group.IsSolvable (Rep k) := squarefree_solvable (by
    rw [show Nat.card (Rep k) = m / d.val from card_carrier _]
    exact hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [propext ((solvable_iso e).trans (solvable_product f))]
  exact l.property.2

theorem result_iso (hs : Squarefree m) (d : ↥m.divisors) (k : Types (m / d.val))
    (l : Rest n d.val P) (f : Rep l.val →* MulAut (Rep k)) :
    Nonempty (Rep (result hs d k l f).val ≃* (Rep k ⋊[f] Rep l.val)) :=
  classOf_iso _ (by unfold Rep; rw [SemidirectProduct.card, card_carrier, card_carrier,
    mul_left_comm, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.property)])

def assemble (hs : Squarefree m) : Data n m P → Part (2 ^ n * m) P
  | ⟨d, k, l, w⟩ => result hs d k l w.out

theorem assemble_injective (hm : Odd m) (hs : Squarefree m) :
    Function.Injective (assemble (n := n) (P := P) hs) := by
  rintro ⟨d, k, l, w⟩ ⟨d', k', l', w'⟩ he
  obtain ⟨e⟩ := (rep_eq _ _).mp (congrArg Subtype.val he)
  obtain ⟨a⟩ := result_iso hs d k l w.out
  obtain ⟨a'⟩ := result_iso hs d' k' l' w'.out
  let j := (a.symm.trans e).trans a'
  have oddK (z : ↥m.divisors) (x : Types (m / z.val)) : Odd (Nat.card (Rep x)) := by
    unfold Rep
    rw [card_carrier]
    exact odd_dvd hm (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors z.property))
  have u := kernelEquiv j (oddK d k) l.property.1 (oddK d' k') l'.property.1
  have v := quotientEquiv j (oddK d k) l.property.1 (oddK d' k') l'.property.1
  have hd : d = d' := by
    have hh := Nat.card_congr v.toEquiv
    unfold Rep at hh
    rw [card_carrier, card_carrier] at hh
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by positivity) hh)
  subst d'
  have hk := (rep_eq k k').mpr ⟨u⟩
  have hl : l = l' := Subtype.ext ((rep_eq _ _).mpr ⟨v⟩)
  subst k'
  subst l'
  have hw : w = w' := by
    refine w.out_eq.symm.trans (Eq.trans ?_ w'.out_eq)
    apply Quotient.sound
    exact ⟨j⟩
  rw [hw]

theorem assemble_surjective (hm : Odd m) (hs : Squarefree m) :
    Function.Surjective (assemble (n := n) (P := P) hs) := by
  rintro ⟨z, hz⟩
  obtain ⟨d, K, L, hk, hl, hf, f, ⟨e⟩⟩ :=
    decompose (n := n) (G := Rep z) hm hs (card_carrier _)
  let k := classOf K hk
  let l := classOf L hl
  obtain ⟨a⟩ := classOf_iso K hk
  obtain ⟨b⟩ := classOf_iso L hl
  have : Group.IsSolvable K := squarefree_solvable (by
    rw [hk]
    exact hs.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.property)))
  have hp : P (Group.IsSolvable (Rep l)) := by
    rw [propext (solvable_iso b), ← propext (solvable_product f), propext (solvable_iso e)]
    exact hz
  let y : Rest n d.val P := ⟨l, free_iso b.symm hf, hp⟩
  let g : Rep l →* MulAut (Rep k) :=
    (MulAut.congr a.symm).toMonoidHom.comp (f.comp b.toMonoidHom)
  let u : K ⋊[f] L ≃* (Rep k ⋊[g] Rep l) := SemidirectProduct.congr' a.symm b.symm
  let w := Quotient.mk (isoRel (Rep k) (Rep l)) g
  refine ⟨⟨d, k, y, w⟩, Subtype.ext ((rep_eq _ _).mpr ?_)⟩
  obtain ⟨r⟩ := result_iso hs d k y w.out
  have hw : Nonempty ((Rep k ⋊[w.out] Rep l) ≃* (Rep k ⋊[g] Rep l)) :=
    Quotient.exact w.out_eq
  exact ⟨((r.trans hw.some).trans u.symm).trans e⟩

/-- Diese Bijektion gilt ohne Klassifikations- und Tabellenhypothesen. -/
def decompositionEquiv (n : ℕ) (P : Prop → Prop) (hm : Odd m) (hs : Squarefree m) :
    Data n m P ≃ Part (2 ^ n * m) P :=
  Equiv.ofBijective (assemble hs) ⟨assemble_injective hm hs, assemble_surjective hm hs⟩

end Hoelder
