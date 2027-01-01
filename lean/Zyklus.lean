import Basis

namespace Mess
variable {a : T} {G D : Type} [Group G] [Group D] {p c : Nat} {u : Nat → Nat}

/-- Ein Untergruppenmodell mit einem zusätzlichen Nebenklassenerzeuger. -/
structure Lift (a : T) (p : Nat) (u : Nat → Nat) (c : Nat) (G : Type) [Group G] where
  b : Nat → G
  t : G
  one : b 0 = 1
  inj : ∀ {i j}, i < a.n → j < a.n → b i = b j → i = j
  mul : ∀ {i j}, i < a.n → j < a.n → b (a.m i j) = b i * b j
  out : ∀ k, 0 < k → k < p → ∀ i, i < a.n → t ^ k ≠ b i
  power : t ^ p = b c
  conj : ∀ i, i < a.n → t * b i = b (u i) * t
  card : Nat.card G = a.n * p

def Lift.word (l : Lift a p u c G) (z : Fin a.n × Fin p) := l.b z.1 * l.t ^ (z.2 : Nat)

theorem Lift.separate (l : Lift a p u c G) (h : valid a = true)
    (x y : Fin a.n × Fin p) (hlt : x.2.val < y.2.val) : l.word x ≠ l.word y := by
  intro he
  let k := y.2.val - x.2.val
  have hk : y.2.val = k + x.2.val := by unfold k; omega
  unfold word at he
  rw [hk, pow_add, ← mul_assoc] at he
  have hxy := mul_right_cancel he
  have hi := ((dataV h).2.1 _ y.1.isLt).1
  apply l.out k (by omega) (by omega) _ (bd h hi.1.2 x.1.isLt)
  rw [l.mul hi.1.2 x.1.isLt, hxy, ← mul_assoc, ← l.mul hi.1.2 y.1.isLt, hi.2, l.one, one_mul]

theorem Lift.bij [Finite G] (l : Lift a p u c G) (h : valid a = true) :
    Function.Bijective l.word := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, l.card]⟩
  intro x y he
  rcases lt_trichotomy x.2.val y.2.val with hl | heq | hr
  · exact False.elim (l.separate h x y hl he)
  · unfold word at he
    rw [heq] at he
    exact Prod.ext (Fin.ext (l.inj x.1.isLt y.1.isLt (mul_right_cancel he))) (Fin.ext heq)
  · exact False.elim (l.separate h y x hr he.symm)

theorem cyclic_iso [Finite G] [Finite D] (h : valid a = true) (hp : 0 < p) (hc : c < a.n)
    (hu : ∀ i, i < a.n → u i < a.n) (l : Lift a p u c G) (r : Lift a p u c D) :
    Nonempty (G ≃* D) := by
  let e := (Equiv.ofBijective l.word (l.bij h)).symm.trans (Equiv.ofBijective r.word (r.bij h))
  have he (i k : Nat) (hi : i < a.n) (hk : k < p) :
      e (l.b i * l.t ^ k) = r.b i * r.t ^ k := by
    let x : Fin a.n × Fin p := (⟨i,hi⟩,⟨k,hk⟩)
    change e ((Equiv.ofBijective l.word (l.bij h)) x) = _
    unfold e
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have eb (i : Nat) (hi : i < a.n) : e (l.b i) = r.b i := by simpa using he i 0 hi hp
  have bl (i : Nat) (hi : i < a.n) (y : G) : e (l.b i * y) = r.b i * e y := by
    obtain ⟨⟨j,k⟩,rfl⟩ := (l.bij h).2 y
    change e (l.b i * (l.b j * l.t ^ (k : Nat))) = r.b i * e (l.b j * l.t ^ (k : Nat))
    rw [← mul_assoc, ← l.mul hi j.isLt, he _ _ (bd h hi j.isLt) k.isLt,
      he _ _ j.isLt k.isLt, r.mul hi j.isLt, mul_assoc]
  have tl (y : G) : e (l.t * y) = r.t * e y := by
    obtain ⟨⟨j,k⟩,rfl⟩ := (l.bij h).2 y
    change e (l.t * (l.b j * l.t ^ (k : Nat))) = r.t * e (l.b j * l.t ^ (k : Nat))
    rw [he _ _ j.isLt k.isLt, ← mul_assoc, l.conj j j.isLt, mul_assoc, ← pow_succ',
      ← mul_assoc r.t, r.conj j j.isLt, mul_assoc, ← pow_succ']
    by_cases hk : k.val + 1 < p
    · exact he _ _ (hu _ j.isLt) hk
    · rw [show k.val + 1 = p by omega, l.power, r.power, bl _ (hu _ j.isLt), eb _ hc]
  have pl (k : Nat) (y : G) : e (l.t ^ k * y) = r.t ^ k * e y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, tl, ih, pow_succ', mul_assoc]
  refine ⟨{ toEquiv := e, map_mul' := ?_ }⟩
  intro x y
  obtain ⟨⟨i,k⟩,rfl⟩ := (l.bij h).2 x
  change e (l.b i * l.t ^ (k : Nat) * y) = e (l.b i * l.t ^ (k : Nat)) * e y
  rw [he _ _ i.isLt k.isLt, mul_assoc, bl _ i.isLt, pl, mul_assoc]
end Mess
