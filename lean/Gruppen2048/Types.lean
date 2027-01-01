module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-!
Gruppen auf einer vorgegebenen endlichen Menge und ihr Quotient nach
Gruppenisomorphie. Keine Klassifikation oder Datenbank wird vorausgesetzt.
-/
@[expose] public section

namespace Gruppen2048

structure Law (n : ℕ) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul one a = a
  right : ∀ a, mul a one = a
  cancel : ∀ a, mul (inv a) a = one

variable {n : ℕ}

instance : Finite (Law n) := by
  apply Finite.of_injective (fun a : Law n => (a.mul, a.one, a.inv))
  rintro ⟨m, e, i, _, _, _, _⟩ ⟨m', e', i', _, _, _, _⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Jeder Tafel ist ihr eigener Trägertyp mit ihrer Gruppenstruktur zugeordnet. -/
def Carrier (_a : Law n) := Fin n

instance (a : Law n) : Fintype (Carrier a) := inferInstanceAs (Fintype (Fin n))

@[simp] theorem card_carrier (a : Law n) : Nat.card (Carrier a) = n := by
  change Nat.card (Fin n) = n
  simp

instance (a : Law n) : Group (Carrier a) where
  mul := a.mul
  one := a.one
  inv := a.inv
  mul_assoc := a.assoc
  one_mul := a.left
  mul_one := a.right
  inv_mul_cancel := a.cancel

def lawIso (n : ℕ) : Setoid (Law n) where
  r a b := Nonempty (Carrier a ≃* Carrier b)
  iseqv := {
    refl := fun _ => ⟨MulEquiv.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

abbrev Types (n : ℕ) := Quotient (lawIso n)

def isoType (a : Law n) : Types n := Quotient.mk (lawIso n) a

theorem isoType_eq_iff (a b : Law n) :
    isoType a = isoType b ↔ Nonempty (Carrier a ≃* Carrier b) :=
  Quotient.eq

/-- Beliebige endliche Gruppen lassen sich durch Umnummerierung darstellen. -/
theorem represented (G : Type*) [Group G] [Finite G] (h : Nat.card G = n) :
    ∃ a : Law n, Nonempty (Carrier a ≃* G) := by
  let := Fintype.ofFinite G
  let e := Fintype.equivFinOfCardEq (α := G) (n := n) (by rwa [← Nat.card_eq_fintype_card])
  let a : Law n := {
    mul := fun x y => e (e.symm x * e.symm y)
    one := e 1
    inv := fun x => e (e.symm x)⁻¹
    assoc := by intros; simp [mul_assoc]
    left := by intros; simp
    right := by intros; simp
    cancel := by intros; simp
  }
  exact ⟨a, ⟨{ toEquiv := e.symm, map_mul' := fun x y => e.symm_apply_apply _ }⟩⟩

noncomputable def numberOfGroups (n : ℕ) := Nat.card (Types n)

end Gruppen2048
