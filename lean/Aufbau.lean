import Zeuge
namespace Mess
open Hoelder Gruppen2048
variable {a : T} {G : Type} [Group G] {p : Nat} {bs as' : List T}

theorem extend [Finite G] {H : Subgroup G} [H.Normal] (hp : p = 2 ∨ p = 3)
    (hi : H.index = p) (h : valid a = true) (hn : a.n ≤ 256) (l : Lab a H)
    (t : G) (ht : ∀ k, 0 < k → k < p → t^k ∉ H) (h3 : p = 3 → t^p = 1)
    (hv : ∀ b ∈ bs, valid b = true) (hx : Exhaust a p bs) : InRow bs G := by
  let b (i : Nat) : G := l.f i
  have bi {i j : Nat} (il : i < a.n) (jl : j < a.n) (he : b i = b j) : i = j :=
    l.inj il jl (Subtype.ext he)
  have bm {i j : Nat} (il : i < a.n) (jl : j < a.n) : b (a.m i j) = b i * b j :=
    congrArg Subtype.val (l.mul il jl)
  have bz : b 0 = 1 := congrArg Subtype.val l.one
  have hu (i : Nat) : ∃ j, j < a.n ∧ b j = MulAut.conj t (b i) := by
    obtain ⟨j,hj,e⟩ := l.sur ((MulAut.conjNormal t) (l.f i))
    exact ⟨j,hj,congrArg Subtype.val e⟩
  choose u ub ue using hu
  have ht' : t^p ∈ H := hi ▸ H.pow_index_mem t
  obtain ⟨c,hc,he⟩ := l.sur ⟨_,ht'⟩
  have ec : b c = t^p := congrArg Subtype.val he
  have tc : t * t^p = t^p * t := (pow_succ' t p).symm.trans (pow_succ t p)
  have hc' := ((dataV h).2.1 c hc).1
  have einv : b (get a.inv c) = (b c)⁻¹ := by
    apply mul_right_cancel (b := b c)
    rw [← bm hc'.1.2 hc, hc'.2, bz, inv_mul_cancel]
  have ha : Action a p u c := by
    refine ⟨fun i _ => ub i, bi (ub 0) (pos h) (by rw [ue,bz,map_one]), ?_, ?_, hc, ?_, ?_, ?_⟩
    · intro i j il jl hij
      apply bi il jl
      apply (MulAut.conj t).injective
      rw [← ue, ← ue,hij]
    · intro i j il jl
      apply bi (ub _) (bd h (ub i) (ub j))
      rw [ue, bm il jl, map_mul, bm (ub i) (ub j), ue,ue]
    · apply bi (ub _) hc
      rw [ue, ec, MulAut.conj_apply, tc, mul_inv_cancel_right]
    · intro i il
      apply bi (by split <;> apply ub) (bd h (bd h hc il) hc'.1.2)
      rw [bm (bd h hc il) hc'.1.2, bm hc il, einv, ec, ← MulAut.conj_apply, map_pow]
      rcases hp with rfl | rfl
      · simp only [show (2:Nat) ≠ 3 by decide, ↓reduceIte, ue, sq, MulAut.mul_apply]
      · simp only [↓reduceIte, ue, pow_succ, pow_zero, MulAut.mul_apply, MulAut.one_apply]
    · intro hp'
      exact bi hc (pos h) (ec.trans ((h3 hp').trans bz.symm))
  apply certified h hn hp hv hx ha
  exact ⟨b,t,bz,bi,bm,fun k hk hk' i _ hmem => ht k hk hk' (hmem.symm ▸ (l.f i).property),
    ec.symm,fun i _ => by rw [ue,MulAut.conj_apply,inv_mul_cancel_right],
    by rw [← l.card,← hi,H.card_mul_index]⟩

def Step (as' : List T) (p : Nat) (bs : List T) :=
  (∀ a ∈ as', valid a = true ∧ a.n ≤ 256 ∧ Exhaust a p bs) ∧ (∀ b ∈ bs, valid b = true)

def All (n : Nat) (bs : List T) := ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → InRow bs G
def NormalRow (k : Nat) (bs : List T) := ∀ (G : Type) [Group G] [Finite G],
  Nat.card G = 2 ^ k * 3 → (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 2^k) → InRow bs G

theorem double [Finite G] (H : Subgroup G) (hi : H.index = 2)
    (ha : InRow as' H) (hs : Step as' 2 bs) : InRow bs G := by
  have := Subgroup.normal_of_index_eq_two hi
  have hex : ∃ t : G, t ∉ H := by
    by_contra! h
    have := Subgroup.index_eq_one.mpr ((H.eq_top_iff').mpr h)
    omega
  obtain ⟨a,hm,⟨l⟩⟩ := ha
  obtain ⟨t,ht⟩ := hex
  obtain ⟨h,hn,hx⟩ := hs.1 a hm
  exact extend (Or.inl rfl) hi h hn l t (fun k hk hk' => by
    rw [show k = 1 by omega,pow_one]; exact ht) (by simp) hs.2 hx

theorem twoStep {k : Nat} (ha : All (2^k) as') (hs : Step as' 2 bs) : All (2^(k+1)) bs := by
  intro G _ _ hG
  obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := k)
    (by rw [hG,pow_succ]; exact dvd_mul_right _ _)
  apply double H _ (ha H hH) hs
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [H.card_mul_index,hG,hH,pow_succ]

theorem threeStep {k : Nat} (ha : All (2^k) as') (hs : Step as' 3 bs) : NormalRow k bs := by
  rintro G _ _ hG ⟨H,hH,he⟩
  obtain ⟨a,hm,⟨l⟩⟩ := ha H he
  obtain ⟨h,hn,hx⟩ := hs.1 a hm
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; exact dvd_mul_left _ _)
  have hi : H.index = 3 := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
    (by rw [H.card_mul_index,hG,he])
  apply extend (Or.inr rfl) hi h hn l t _ (fun _ => ht ▸ pow_orderOf_eq_one t) hs.2 hx
  intro i hi' hil hm'
  have hd := H.orderOf_dvd_natCard hm'
  rw [orderOf_pow' _ hi'.ne',ht,he] at hd
  have h3 : 3 ∣ 2 ^ k := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> exact hd
  exact Nat.prime_three.ne_one (((show Nat.Coprime 3 2 by decide).pow_right k).eq_one_of_dvd h3)

theorem mixedStep {k : Nat} {cs : List T} (ha : NormalRow k as')
    (hb : NormalRow (k+1) cs) (inc : ∀ t ∈ cs, t ∈ bs) (hs : Step as' 2 bs) :
    All (2^(k+1)*3) bs := by
  intro G _ _ hG
  by_cases hn : ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 2^(k+1)
  · obtain ⟨t,ht,he⟩ := hb G hG hn
    exact ⟨t, inc t ht, he⟩
  let P : Sylow 2 G := Classical.arbitrary _
  let N := P.toSubgroup.normalCore
  obtain ⟨e⟩ := (quotient_three hG P).2.mp hn
  have h6 : Nat.card (G ⧸ N) = 6 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]; rfl
  obtain ⟨B,hB⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ⧸ N) 3 (n := 1)
    (by rw [h6]; decide)
  let H := B.comap (QuotientGroup.mk' N)
  have hi : H.index = 2 := by
    unfold H
    rw [B.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
    have hc := B.card_mul_index
    rw [h6,hB,pow_one] at hc
    omega
  have hle : N ≤ H := (QuotientGroup.ker_mk' N) ▸ Subgroup.ker_le_comap (QuotientGroup.mk' N) B
  rw [pow_succ] at hG
  have hH := H.card_mul_index
  rw [hi] at hH
  have hc := N.card_mul_index
  rw [N.index_eq_card,h6] at hc
  apply double H hi _ hs
  apply ha H (by omega)
  refine ⟨N.subgroupOf H, inferInstance, ?_⟩
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
  omega

theorem base {a : T} (h : valid a = true) (hn : a.n = 1) : All 1 [a] := by
  intro G _ _ hG
  have := (Nat.card_eq_one_iff_unique.mp hG).1
  refine ⟨a,.head _,⟨fun _ => 1,rfl,?_,fun x => ⟨0,pos h,Subsingleton.elim _ _⟩,?_⟩⟩
  · intro i j hi hj _; omega
  · intros; exact (one_mul _).symm
end Mess
