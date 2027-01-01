import Hoelder.RestDrei
import Mathlib.GroupTheory.IndexNormal
/-! Unbeschränkte natürliche Zahlen, je acht Bit für einen Tabelleneintrag.
    Die Beweise brauchen keine Annahme über das Packprogramm. -/
namespace Mess
open Gruppen2048 Hoelder

def get (w i : Nat) := (w >>> (8*i)) % 256
def every (n : Nat) (f : Nat → Bool) := (List.range n).all f
theorem ev {n : Nat} {f : Nat → Bool} : every n f = true ↔ ∀ i, i < n → f i = true := by
  simp only [every, List.all_eq_true, List.mem_range]

structure T where
  n : Nat
  table : Nat
  inv : Nat
  gens : List Nat
  prev : Nat
  edge : Nat
  deriving DecidableEq

def T.m (a : T) (i j : Nat) := get a.table (i*a.n+j)
def T.step (a : T) (i : Nat) := get a.prev i
def T.gen (a : T) (i : Nat) := get a.edge i

def basic (a : T) := decide (0 < a.n) && every a.n fun i =>
  (a.m 0 i == i) && (a.m i 0 == i) && decide (get a.inv i < a.n) &&
  (a.m (get a.inv i) i == 0) && every a.n fun j => decide (a.m i j < a.n)
def paths (a : T) := (a.gens.all fun g => decide (g < a.n)) &&
  every a.n fun i => (i == 0) ||
    (decide (a.step i < i) && a.gens.contains (a.gen i) && (a.m (a.step i) (a.gen i) == i))
def assoc (a : T) := a.gens.all fun g => every a.n fun i => every a.n fun j =>
  a.m (a.m i j) g == a.m i (a.m j g)
def valid (a : T) := basic a && paths a && assoc a

variable {a : T} {G D : Type} [Group G] [Group D]

structure Lab (a : T) (G : Type) [Group G] where
  f : Nat → G
  one : f 0 = 1
  inj : ∀ {i j}, i < a.n → j < a.n → f i = f j → i = j
  sur : ∀ x : G, ∃ i, i < a.n ∧ f i = x
  mul : ∀ {i j}, i < a.n → j < a.n → f (a.m i j) = f i * f j

def Fits (a : T) (G : Type) [Group G] := Nonempty (Lab a G)

theorem dataV (h : valid a = true) :
    0 < a.n ∧ (∀ i, i < a.n → (((a.m 0 i = i ∧ a.m i 0 = i) ∧ get a.inv i < a.n) ∧
        a.m (get a.inv i) i = 0) ∧ ∀ j, j < a.n → a.m i j < a.n) ∧
    (∀ g ∈ a.gens, g < a.n) ∧ (∀ i, i < a.n → i = 0 ∨
      (a.step i < i ∧ a.gen i ∈ a.gens) ∧ a.m (a.step i) (a.gen i) = i) ∧
    ∀ g ∈ a.gens, ∀ i, i < a.n → ∀ j, j < a.n → a.m (a.m i j) g = a.m i (a.m j g) := by
  simp only [valid, basic, paths, assoc, Bool.and_eq_true, Bool.or_eq_true, ev,
    decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩

theorem pos (h : valid a = true) : 0 < a.n := (dataV h).1
theorem bd (h : valid a = true) {i j : Nat} (hi : i < a.n) (hj : j < a.n) :
    a.m i j < a.n := ((dataV h).2.1 i hi).2 j hj

theorem walk (h : valid a = true) (P : Nat → Prop) (hz : P 0)
    (hs : ∀ i, i < a.n → P i → ∀ g ∈ a.gens, P (a.m i g)) :
    ∀ i, i < a.n → P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases (dataV h).2.2.2.1 i hi with rfl | ⟨⟨hlt,hg⟩,he⟩
    · exact hz
    · exact he ▸ hs _ (hlt.trans hi) (ih _ hlt (hlt.trans hi)) _ hg

theorem assoc_full (h : valid a = true) (i j : Nat) (hi : i < a.n) (hj : j < a.n) :
    ∀ k, k < a.n → a.m (a.m i j) k = a.m i (a.m j k) := by
  obtain ⟨_, hb, _, _, ha⟩ := dataV h
  apply walk h (fun k => a.m (a.m i j) k = a.m i (a.m j k))
  · rw [(hb _ (bd h hi hj)).1.1.1.2, (hb _ hj).1.1.1.2]
  · intro k hk ih g hg
    rw [← ha g hg _ (bd h hi hj) _ hk, ih, ha g hg _ hi _ (bd h hj hk), ha g hg _ hj _ hk]

theorem realize (h : valid a = true) :
    ∃ b : Law a.n, Fits a (Carrier b) := by
  obtain ⟨hn,hb,_⟩ := dataV h
  let b : Law a.n := {
    one := ⟨0,hn⟩
    mul i j := ⟨a.m i j, bd h i.isLt j.isLt⟩
    inv i := ⟨get a.inv i, (hb _ i.isLt).1.1.2⟩
    assoc i j k := Fin.ext (assoc_full h _ _ i.isLt j.isLt _ k.isLt)
    left i := Fin.ext (hb _ i.isLt).1.1.1.1
    right i := Fin.ext (hb _ i.isLt).1.1.1.2
    cancel i := Fin.ext (hb _ i.isLt).1.2 }
  let f (i : Nat) : Carrier b := if hi : i < a.n then (⟨i,hi⟩ : Fin a.n) else b.one
  have he (i : Nat) (hi : i < a.n) : f i = (⟨i, hi⟩ : Fin a.n) := by simp [f, hi]; rfl
  refine ⟨b, ⟨f, he 0 hn, ?_, ?_, ?_⟩⟩
  · intro i j hi hj hij
    exact congrArg Fin.val ((he i hi).symm.trans (hij.trans (he j hj)))
  · intro x
    change Fin a.n at x
    exact ⟨x, x.isLt, he x x.isLt⟩
  · intro i j hi hj
    rw [he _ (bd h hi hj), he _ hi, he _ hj]
    rfl

noncomputable def Lab.eqv (l : Lab a G) : Fin a.n ≃ G :=
  Equiv.ofBijective (fun i => l.f i) ⟨fun i j he => Fin.ext (l.inj i.isLt j.isLt he), by
    intro x
    obtain ⟨i,hi,he⟩ := l.sur x
    exact ⟨⟨i,hi⟩,he⟩⟩
theorem Lab.card (l : Lab a G) : Nat.card G = a.n :=
  (Nat.card_congr l.eqv.symm).trans (Nat.card_fin _)
def Lab.move (l : Lab a G) (e : G ≃* D) : Lab a D where
  f i := e (l.f i)
  one := by rw [l.one, map_one]
  inj hi hj he := l.inj hi hj (e.injective he)
  sur y := by
    obtain ⟨i,hi,he⟩ := l.sur (e.symm y)
    exact ⟨i,hi, by rw [he, e.apply_symm_apply]⟩
  mul hi hj := by rw [l.mul hi hj, map_mul]

theorem same (h : valid a = true) (l : Lab a G) (r : Lab a D) : Nonempty (G ≃* D) := by
  let e := l.eqv.symm.trans r.eqv
  have he (i : Nat) (hi : i < a.n) : e (l.f i) = r.f i := by
    change r.eqv (l.eqv.symm (l.eqv ⟨i,hi⟩)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨{ toEquiv := e, map_mul' := ?_ }⟩
  intro x y
  obtain ⟨i,hi,rfl⟩ := l.sur x
  obtain ⟨j,hj,rfl⟩ := l.sur y
  change e (l.f i * l.f j) = e (l.f i) * e (l.f j)
  rw [← l.mul hi hj, he _ (bd h hi hj), he i hi, he j hj, r.mul hi hj]
end Mess
