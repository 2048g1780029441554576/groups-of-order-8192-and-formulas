import Suche
namespace Mess
variable {a b : T} {G D : Type} [Group G] [Group D] {p c w : Nat} {u : Nat → Nat}

def link (a b : T) (p w c r z : Nat) :=
  let v := get r
  (decide (z < b.n) && (b.n == a.n * p) && (v 0 == 0)) &&
  (every a.n fun i => decide (v i < b.n) && ((v i == 0) == (i == 0)) &&
    (!(z == v i) && (!(p == 3) || !(b.m z z == v i))) &&
    (b.m z (v i) == b.m (v (get w i)) z)) &&
  (a.gens.all fun g => every a.n fun i => v (a.m i g) == b.m (v i) (v g)) &&
  ((if p == 3 then b.m (b.m z z) z else b.m z z) == v c)

theorem link_iso [Finite G] [Finite D] (h : valid a = true) (hb : valid b = true)
    (hp : p = 2 ∨ p = 3) (hu : Action a p u c) (l : Lift a p u c G) (d : Lab b D)
    (hw : ∀ i, i < a.n → get w i = u i) {r z : Nat} (hr : link a b p w c r z = true) :
    Nonempty (G ≃* D) := by
  simp only [link, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_true_eq, List.all_eq_true, ev, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨hz,he⟩,h0⟩,hi⟩,hg⟩,hc⟩ := hr
  let f (i : Nat) := d.f (get r i)
  have f0 : f 0 = 1 := by unfold f; rw [h0,d.one]
  have vr (i : Nat) (hil : i < a.n) : get r i < b.n := (hi i hil).1.1.1
  have fm (i : Nat) (hil : i < a.n) (g : Nat) (hgm : g ∈ a.gens) :
      f (a.m i g) = f i * f g := by
    unfold f
    rw [hg _ hgm _ hil, d.mul (vr i hil) (vr g ((dataV h).2.2.1 g hgm))]
  have m (i : Nat) (hil : i < a.n) : ∀ j, j < a.n → f (a.m i j) = f i * f j := by
    apply walk h (fun j => f (a.m i j) = f i * f j)
    · rw [((dataV h).2.1 _ hil).1.1.1.2,f0,mul_one]
    · intro j hj ih g hgm
      rw [← assoc_full h _ _ hil hj _ ((dataV h).2.2.1 g hgm), fm _ (bd h hil hj) g hgm,
        ih, fm _ hj g hgm, mul_assoc]
  refine cyclic_iso h (by omega) hu.hc hu.bound l
    ⟨f, d.f z, f0, ?_, fun {_ _} il jl => m _ il _ jl, ?_, ?_, ?_, d.card.trans he⟩
  · intro i j il jl hij
    obtain ⟨⟨_,hk⟩,hk0⟩ := ((dataV h).2.1 _ jl).1
    have hh : f (a.m (get a.inv j) i) = f 0 := by rw [m _ hk _ il, hij, ← m _ hk _ jl, hk0]
    have hi0 := d.inj (vr _ (bd h hk il)) (vr _ (pos h)) hh
    rw [h0] at hi0
    have hm := (hi _ (bd h hk il)).1.1.2
    rw [hi0, beq_self_eq_true] at hm
    have hz' := beq_iff_eq.mp hm.symm
    obtain ⟨q,⟨s⟩⟩ := realize h
    apply s.inj il jl
    apply mul_left_cancel (a := s.f (get a.inv j))
    rw [← s.mul hk il, ← s.mul hk jl, hk0,hz']
  · intro k hk hk' i il
    rcases (show k = 1 ∨ (k = 2 ∧ p = 3) by omega) with rfl | ⟨rfl,rfl⟩
    · rw [pow_one]
      exact fun he' => (hi i il).1.2.1 (d.inj hz (vr _ il) he')
    · rw [sq, ← d.mul hz hz]
      exact fun he' => ((hi i il).1.2.2.resolve_left (by simp)) (d.inj (bd hb hz hz) (vr _ il) he')
  · unfold f
    rcases hp with rfl | rfl
    · simp at hc
      rw [sq, ← d.mul hz hz, hc]
    · simp at hc
      rw [pow_succ, sq, ← d.mul hz hz, ← d.mul (bd hb hz hz) hz, hc]
  · intro i il
    unfold f
    rw [← d.mul hz (vr _ il), ← d.mul (vr _ (hu.bound i il)) hz, (hi _ il).2, hw _ il]

abbrev Witness := Nat × Nat × Nat

def check (a : T) (p : Nat) (bs : List T) : List (Nat × Nat) → List Witness → Bool
  | [], [] => true
  | (w,c)::cs, (j,r,z)::ws =>
    (match bs[j]? with
     | some b => link a b p w c r z
     | none => false) && check a p bs cs ws
  | _, _ => false

def InRow (bs : List T) (G : Type) [Group G] := ∃ b ∈ bs, Fits b G

def Exhaust (a : T) (p : Nat) (bs : List T) : Prop :=
  ∀ q ∈ casesOf a p, ∃ cs ws, q ∈ cs ∧ check a p bs cs ws = true

theorem certified [Finite G] (h : valid a = true) (hn : a.n ≤ 256)
    (hp : p = 2 ∨ p = 3) {bs : List T} (hv : ∀ b ∈ bs, valid b = true)
    (hx : Exhaust a p bs)
    (hu : Action a p u c) (l : Lift a p u c G) : InRow bs G := by
  obtain ⟨w,hw,he⟩ := covered h hn hu
  obtain ⟨cs,ws,hw,hs⟩ := hx _ hw
  induction cs generalizing ws with
  | nil => simp at hw
  | cons d cs ih =>
    cases ws with
    | nil => simp [check] at hs
    | cons x ws =>
      obtain ⟨j,r,z⟩ := x
      obtain ⟨v,k⟩ := d
      rw [check, Bool.and_eq_true] at hs
      rcases List.mem_cons.mp hw with hh | hh
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        cases hj : bs[j]? with
        | none => simp [hj] at hs
        | some b =>
          have hmem := List.mem_of_getElem? hj
          obtain ⟨q,⟨s⟩⟩ := realize (hv b hmem)
          obtain ⟨e⟩ := link_iso h (hv b hmem) hp hu l s he (r := r) (z := z) (by simpa [hj] using hs.1)
          exact ⟨b,hmem,⟨s.move e.symm⟩⟩
      · exact ih ws hh hs.2
end Mess

namespace Mess
def tailCases (a : T) (p k v : Nat) :=
  (complete a (a.n-k) k v).flatMap fun w => (squares a p w).map fun c => (w,c)

lemma splitComplete (a : T) (k l i v w : Nat) (h : w ∈ complete a (l+k) i v) :
    ∃ r ∈ complete a k i v, w ∈ complete a l (i+k) r := by
  induction k generalizing i v with
  | zero => exact ⟨v,.head _,h⟩
  | succ k ih =>
    rw [← Nat.add_assoc, complete] at h
    obtain ⟨y,hy,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,he⟩ := ih _ _ hw
    exact ⟨r, List.mem_flatMap.mpr ⟨y,hy,hr⟩, by rwa [show i+(k+1)=i+1+k by omega]⟩

theorem exhaust_parts {a : T} {p k : Nat} {bs : List T} (h : k ≤ a.n)
    (hs : ∀ v ∈ complete a k 0 0, ∃ ws, check a p bs (tailCases a p k v) ws = true) :
    Exhaust a p bs := by
  intro q hq
  obtain ⟨w, hw, hc⟩ := List.mem_flatMap.mp hq
  have hh : w ∈ complete a (a.n-k+k) 0 0 := by rwa [Nat.sub_add_cancel h]
  obtain ⟨v,hv,he⟩ := splitComplete a k _ _ _ _ hh
  rw [zero_add] at he
  obtain ⟨ws,ht⟩ := hs v hv
  exact ⟨_,ws,List.mem_flatMap.mpr ⟨w,he,hc⟩,ht⟩

theorem exhaust_all {a : T} {p : Nat} {bs : List T} {ws : List Witness}
    (h : check a p bs (casesOf a p) ws = true) : Exhaust a p bs :=
  fun _ hq => ⟨_,_,hq,h⟩
end Mess
