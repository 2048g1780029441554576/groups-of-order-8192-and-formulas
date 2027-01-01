import Zyklus
namespace Mess
variable {a : T} {u : Nat → Nat} {p c : Nat}

def put (w i y : Nat) := w + (y <<< (8*i))

theorem fresh {w i y : Nat} (h : w < 2 ^ (8*i)) (hy : y < 256) :
    get (put w i y) i = y ∧ put w i y < 2 ^ (8*(i+1)) ∧
    ∀ j, j < i → get (put w i y) j = get w j := by
  unfold put get
  rw [Nat.shiftLeft_eq, mul_comm y]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt hy]
  · rw [Nat.mul_add, mul_one, pow_add]
    exact lt_of_lt_of_le (b := 2 ^ (8*i) * (y+1)) (by rw [mul_add,mul_one,add_comm]; exact Nat.add_lt_add_left h _)
      (Nat.mul_le_mul_left _ hy)
  · intro j hj
    have hu : 2 ^ (8*i) = 2 ^ (8*j) * (256 * 2 ^ (8*i-(8*j+8))) := by
      change _ = _ * (2^8 * _)
      rw [← pow_add, ← pow_add, show 8*j + (8 + (8*i-(8*j+8))) = 8*i by omega]
    rw [hu, mul_assoc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by positivity), mul_assoc, Nat.add_mul_mod_self_left]

structure Action (a : T) (p : Nat) (u : Nat → Nat) (c : Nat) : Prop where
  bound : ∀ i, i < a.n → u i < a.n
  zero : u 0 = 0
  inj : ∀ {i j}, i < a.n → j < a.n → u i = u j → i = j
  mul : ∀ {i j}, i < a.n → j < a.n → u (a.m i j) = a.m (u i) (u j)
  hc : c < a.n
  fixc : u c = c
  twist : ∀ i, i < a.n → (if p = 3 then u (u (u i)) else u (u i)) = a.m (a.m c i) (get a.inv c)
  split3 : p = 3 → c = 0

def choices (a : T) (w i : Nat) : List Nat :=
  if i == 0 then [0] else
  if a.gen i < i then [a.m (get w (a.step i)) (get w (a.gen i))] else
    (List.range a.n).filter fun y =>
      ((a.m y y == 0) == (a.m i i == 0)) && every i fun j => !(get w j == y)

def complete (a : T) : Nat → Nat → Nat → List Nat
  | 0, _, w => [w]
  | k+1, i, w => (choices a w i).flatMap fun y => complete a k (i+1) (put w i y)

def autTest (a : T) (w : Nat) :=
  a.gens.all fun g => every a.n fun i => get w (a.m i g) == a.m (get w i) (get w g)

def squares (a : T) (p w : Nat) : List Nat :=
  let v := get w
  if p == 3 then
    if a.gens.all (fun i => v (v (v i)) == i) && autTest a w then [0] else []
  else if autTest a w then
    (List.range a.n).filter fun c => (v c == c) && a.gens.all fun i =>
      v (v i) == a.m (a.m c i) (get a.inv c)
  else []

def casesOf (a : T) (p : Nat) :=
  (complete a a.n 0 0).flatMap fun w => (squares a p w).map fun c => (w,c)

theorem covered (h : valid a = true) (hn : a.n ≤ 256) (hu : Action a p u c) :
    ∃ w, (w,c) ∈ casesOf a p ∧ ∀ i, i < a.n → get w i = u i := by
  obtain ⟨hn0,hb,hg,hp,_⟩ := dataV h
  have aux (k i w : Nat) (he : i + k = a.n) (hw : w < 2 ^ (8*i))
      (hs : ∀ j, j < i → get w j = u j) :
      ∃ v, v ∈ complete a k i w ∧ ∀ j, j < a.n → get v j = u j := by
    induction k generalizing i w with
    | zero =>
      rw [add_zero] at he
      exact ⟨w, List.mem_singleton.mpr rfl, he ▸ hs⟩
    | succ k ih =>
      have hi : i < a.n := by omega
      have hy : u i ∈ choices a w i := by
        unfold choices
        split
        next hz => rw [beq_iff_eq.mp hz, hu.zero]; exact .head _
        split
        next hg' =>
          rcases hp i hi with hz | ⟨⟨hlt,_⟩,hm⟩
          · omega
          rw [List.mem_singleton, hs _ hlt, hs _ hg', ← hu.mul (hlt.trans hi) (hg'.trans hi), hm]
        · refine List.mem_filter.mpr ⟨List.mem_range.mpr (hu.bound i hi), Bool.and_eq_true_iff.mpr ⟨?_, ev.mpr ?_⟩⟩
          · rw [← hu.mul hi hi]
            apply beq_iff_eq.mpr
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            exact ⟨fun he' => hu.inj (bd h hi hi) hn0 (he'.trans hu.zero.symm),
              fun he' => by rw [he', hu.zero]⟩
          · intro j hj
            simp only [hs j hj, Bool.not_eq_true', beq_eq_false_iff_ne]
            exact fun he' => hj.ne (hu.inj (hj.trans hi) hi he')
      obtain ⟨hy',hh,hr⟩ := fresh hw ((hu.bound i hi).trans_le hn)
      obtain ⟨v,hv,hev⟩ := ih (i+1) _ (by omega) hh (by
        intro j hj
        rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj'
        · exact hy'
        · rw [hr j hj', hs j hj'])
      exact ⟨v, List.mem_flatMap.mpr ⟨u i, hy, hv⟩, hev⟩
  obtain ⟨w,hw,he⟩ := aux a.n 0 0 (zero_add _) (by decide) (by simp)
  have ht : autTest a w = true := by
    apply List.all_eq_true.mpr
    intro g hgm
    apply ev.mpr
    intro i hi
    have hgi := hg g hgm
    rw [he _ (bd h hi hgi), he _ hi, he _ hgi, hu.mul hi hgi, beq_self_eq_true]
  refine ⟨w,List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨c, ?_, rfl⟩⟩,he⟩
  unfold squares
  dsimp only
  split
  next h3 =>
    have h3' := beq_iff_eq.mp h3
    have hc := hu.split3 h3'
    have hhh : (a.gens.all fun i => get w (get w (get w i)) == i) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hil := hg i hi
      have hx := hu.twist i hil
      have hi0 := (hb 0 hn0).1
      have hz : get a.inv 0 = 0 := (hb _ hi0.1.2).1.1.1.2.symm.trans hi0.2
      rw [ite_eq_left h3', hc, hz, (hb i hil).1.1.1.1, (hb i hil).1.1.1.2] at hx
      rw [he _ hil, he _ (hu.bound _ hil), he _ (hu.bound _ (hu.bound _ hil)), hx, beq_self_eq_true]
    simp [hhh, ht, hc]
  next h3 =>
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hu.hc, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · rw [he c hu.hc, hu.fixc, beq_self_eq_true]
    · apply List.all_eq_true.mpr
      intro i hi
      have hil := hg i hi
      have hx := hu.twist i hil
      rw [ite_eq_right (mt beq_iff_eq.mpr h3)] at hx
      rw [he _ hil, he _ (hu.bound _ hil), hx, beq_self_eq_true]
end Mess
