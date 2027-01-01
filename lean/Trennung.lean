import Aufbau
namespace Mess
open Gruppen2048 Hoelder

def total : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | n+1, f => total n f + f n
def hit (x y : Nat) : Nat := if x == y then 1 else 0
def pw (a : T) (x : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => a.m (pw a x n) x

def code (a : T) (x : Nat) :=
  total a.n (fun i => hit (pw a x i) 0) * 4096 +
  total a.n (fun j => hit (a.m j x) (a.m x j)) * 64 +
  total a.n (fun j => hit (a.m j j) x)
def sig (a : T) := total a.n fun i => (code a i)^2

variable {a b : T} {G : Type} [Group G] {n : Nat} {bs : List T}

theorem total_eq (n : Nat) (f : Nat → Nat) : total n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

theorem sameSum (l : Lab a G) (r : Lab b G) (f g : Nat → Nat)
    (h : ∀ i j, i < a.n → j < b.n → l.f i = r.f j → f i = g j) :
    total a.n f = total b.n g := by
  rw [total_eq,total_eq]
  apply Fintype.sum_equiv (l.eqv.trans r.eqv.symm)
  intro x
  apply h _ _ x.isLt (Fin.isLt _)
  exact (r.eqv.apply_symm_apply (l.eqv x)).symm

theorem powLab (ha : valid a = true) (l : Lab a G) {i : Nat} (hi : i < a.n) (k : Nat) :
    pw a i k < a.n ∧ l.f (pw a i k) = l.f i ^ k := by
  induction k with
  | zero => exact ⟨pos ha, by rw [pw, l.one, pow_zero]⟩
  | succ k ih => exact ⟨bd ha ih.1 hi,by rw [pw,l.mul ih.1 hi, ih.2, pow_succ]⟩

theorem hit_eq (l : Lab a G) [DecidableEq G] {x y : Nat} (hx : x < a.n) (hy : y < a.n) :
    hit x y = if l.f x = l.f y then 1 else 0 := by
  simp only [hit, beq_iff_eq, show l.f x = l.f y ↔ x = y from ⟨l.inj hx hy, congrArg _⟩]

theorem separates (ha : valid a = true) (hb : valid b = true) (l : Lab a G) (r : Lab b G) :
    sig a = sig b := by
  classical
  unfold sig
  apply sameSum l r
  intro i j hi hj he
  have hp : total a.n (fun k => hit (pw a i k) 0) = total b.n (fun k => hit (pw b j k) 0) := by
    have hc := l.card.symm.trans r.card
    generalize h1 : a.n = u
    generalize h2 : b.n = v
    have huv := h1.symm.trans (hc.trans h2)
    subst v
    congr 1
    funext k
    rw [hit_eq l (powLab ha l hi k).1 (pos ha), hit_eq r (powLab hb r hj k).1 (pos hb),
      (powLab ha l hi k).2,(powLab hb r hj k).2, he,l.one,r.one]
  have hc : total a.n (fun k => hit (a.m k i) (a.m i k)) =
      total b.n (fun k => hit (b.m k j) (b.m j k)) := by
    apply sameSum l r
    intro x y hx hy hxy
    rw [hit_eq l (bd ha hx hi) (bd ha hi hx), hit_eq r (bd hb hy hj) (bd hb hj hy),
      l.mul hx hi,l.mul hi hx,r.mul hy hj,r.mul hj hy,he,hxy]
  have hs : total a.n (fun k => hit (a.m k k) i) = total b.n (fun k => hit (b.m k k) j) := by
    apply sameSum l r
    intro x y hx hy hxy
    rw [hit_eq l (bd ha hx hx) hi, hit_eq r (bd hb hy hy) hj, l.mul hx hx, r.mul hy hy, he, hxy]
  rw [code,code,hp,hc,hs]

structure Census (n : Nat) (bs : List T) : Prop where
  all : All n bs
  ok : ∀ a ∈ bs, valid a = true ∧ a.n = n
  sep : (bs.map sig).Nodup

theorem Census.enum (h : Census n bs) :
    ∃ e : Fin bs.length ≃ Types n, ∀ i, Fits (bs.get i) (Rep (e i)) := by
  have aux (i : Fin bs.length) : ∃ t : Types n, Fits (bs.get i) (Rep t) := by
    obtain ⟨ha,hn⟩ := h.ok _ (bs.get_mem i)
    obtain ⟨q,⟨l⟩⟩ := realize ha
    have hc := (card_carrier q).trans hn
    obtain ⟨e⟩ := classOf_iso _ hc
    exact ⟨_,⟨l.move e.symm⟩⟩
  choose t ht using aux
  have hbij : Function.Bijective t := by
    constructor
    · intro i j he
      obtain ⟨l⟩ := ht i
      obtain ⟨r⟩ := ht j
      obtain ⟨e⟩ := (rep_eq _ _).mp he
      have hh := separates (h.ok _ (bs.get_mem i)).1 (h.ok _ (bs.get_mem j)).1 (l.move e) r
      have hi := List.nodup_iff_injective_getElem.mp h.sep
      have heq := hi (a₁ := ⟨i.val,by simp⟩) (a₂ := ⟨j.val,by simp⟩) (by simpa using hh)
      exact Fin.ext (congrArg (fun x : Fin (bs.map sig).length => x.val) heq)
    · intro y
      obtain ⟨a,ha,⟨l⟩⟩ := h.all (Rep y) (card_carrier _)
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨r⟩ := ht i
      exact ⟨i,(rep_eq _ _).mpr (same (h.ok _ (bs.get_mem i)).1 r l)⟩
  exact ⟨Equiv.ofBijective t hbij,ht⟩

theorem Census.count (h : Census n bs) : numberOfGroups n = bs.length := by
  obtain ⟨e,_⟩ := h.enum
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)
end Mess
