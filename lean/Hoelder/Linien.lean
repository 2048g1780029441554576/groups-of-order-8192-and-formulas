import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite

/-! Der Geradenfaktor der Hölder-Summe, einschließlich Dimension null.
Die Produktzerlegung über die freie Wirkung folgt der Idee aus
Mathlib.LinearAlgebra.Projectivization.Cardinality. -/
namespace Hoelder

def h (r u : ℕ) := (u.primeFactors.filter (fun q => r ∣ q - 1)).card

def H (t u : ℕ) : ℕ := ∏ r ∈ t.primeFactors, (r ^ h r u - 1) / (r - 1)

abbrev Lines (r k : ℕ) :=
  Quotient (MulAction.orbitRel (ZMod r)ˣ {v : Fin k → ZMod r // v ≠ 0})

theorem lines_exact (r k : ℕ) [hr : Fact r.Prime] :
    Nat.card (Lines r k) * (r - 1) = r ^ k - 1 := by
  classical
  let V := Fin k → ZMod r
  let e : {v : V // v ≠ 0} ≃ Lines r k × (ZMod r)ˣ :=
    MulAction.selfEquivOrbitsQuotientProd fun v => by
      ext a
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
      refine ⟨fun ha => ?_, by rintro rfl; exact one_smul _ _⟩
      obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := by
        by_contra! hz
        exact v.property (funext hz)
      apply Units.ext
      apply mul_right_cancel₀ hi
      change a.val * v.val i = 1 * v.val i
      rw [one_mul]
      exact congrFun (congrArg Subtype.val ha) i
  have hc : Nat.card (ZMod r)ˣ = r - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  have hv : Nat.card {v : V // v ≠ 0} = r ^ k - 1 := by
    rw [Nat.card_eq_fintype_card]
    simp [V, ZMod.card]
  rw [← hc, ← Nat.card_prod, ← Nat.card_congr e, hv]

theorem lines_card (r k : ℕ) [hr : Fact r.Prime] :
    Nat.card (Lines r k) = (r ^ k - 1) / (r - 1) := by
  rw [← lines_exact r k, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hr.out.one_lt)]

abbrev Choices (t u : ℕ) := (r : ↥t.primeFactors) → Lines r.val (h r.val u)

instance (t u : ℕ) : Finite (Choices t u) := by
  have : ∀ r : ↥t.primeFactors, Finite (Lines r.val (h r.val u)) := fun r => by
    have : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    infer_instance
  unfold Choices
  infer_instance

theorem choices_card (t u : ℕ) : Nat.card (Choices t u) = H t u := by
  unfold Choices H
  rw [Nat.card_pi, ← Finset.prod_coe_sort t.primeFactors (fun r => (r ^ h r u - 1) / (r - 1))]
  apply Finset.prod_congr rfl
  intro r _
  have : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
  exact lines_card _ _

end Hoelder
