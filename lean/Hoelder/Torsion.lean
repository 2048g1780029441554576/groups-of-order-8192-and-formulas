import Hoelder.Erzeuger

/-! Die Untergruppen der Einheiten einer vorgegebenen quadratfreien Ordnung
werden über ihre Erzeuger gezählt. Dies benötigt keine Auswahl primitiver Wurzeln. -/
noncomputable section
namespace Hoelder

abbrev Torsion (A : Type) [Group A] (r : ℕ) := {x : A // x ^ r = 1}

variable {A : Type} [Group A] {r q u t : ℕ}

lemma exact_prime [Finite A] (hr : Nat.Prime r) :
    Nat.card (Exact A r) = Nat.card (Torsion A r) - 1 := by
  classical
  let e : Exact A r ≃ {x : Torsion A r // ¬ x.val = 1} := {
    toFun x := ⟨⟨x.val, orderOf_dvd_iff_pow_eq_one.mp x.property.dvd⟩,
      fun h => hr.ne_one (x.property.symm.trans (orderOf_eq_one_iff.mpr h))⟩
    invFun z := ⟨z.val.val, ((Nat.dvd_prime hr).mp
      (orderOf_dvd_iff_pow_eq_one.mpr z.val.property)).resolve_left
      (mt orderOf_eq_one_iff.mp z.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  have ho : Nat.card {x : Torsion A r // x.val = 1} = 1 := by
    have : Nonempty {x : Torsion A r // x.val = 1} := ⟨⟨⟨1,one_pow _⟩,rfl⟩⟩
    have : Subsingleton {x : Torsion A r // x.val = 1} :=
      ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
    exact Nat.card_unique
  rw [Nat.card_congr e, ← Nat.card_congr (Equiv.sumCompl (fun x : Torsion A r => x.val = 1)),
    Nat.card_sum, ho, Nat.add_sub_cancel_left]

lemma torsion_equiv {B : Type} [Group B] (e : A ≃* B) (r : ℕ) :
    Nat.card (Torsion A r) = Nat.card (Torsion B r) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv e.toEquiv fun x => by
    change x ^ r = 1 ↔ e x ^ r = 1
    rw [← map_pow, ← map_one e, e.injective.eq_iff]

lemma torsion_mul (hc : Nat.Coprime q u) (r : ℕ) :
    Nat.card (Torsion (X (q*u)) r) =
      Nat.card (Torsion (X q) r) * Nat.card (Torsion (X u) r) := by
  rw [torsion_equiv ((Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans
    MulEquiv.prodUnits), ← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun x => (⟨x.val.1, congrArg Prod.fst x.property⟩,
                       ⟨x.val.2, congrArg Prod.snd x.property⟩)
    invFun := fun y => ⟨(y.1.val, y.2.val), Prod.ext y.1.property y.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

lemma torsion_prime (hr : Nat.Prime r) (hq : Nat.Prime q) :
    Nat.card (Torsion (X q) r) = if r ∣ q-1 then r else 1 := by
  have : Fact q.Prime := ⟨hq⟩
  change Nat.card (powMonoidHom (α := X q) r).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.card_zmod]
  split
  · exact Nat.gcd_eq_right ‹_›
  · exact (hr.coprime_iff_not_dvd.mpr ‹_›).symm.gcd_eq_one

theorem torsion_card (hr : Nat.Prime r) (hu : Squarefree u) :
    Nat.card (Torsion (X u) r) = r ^ h r u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases h1 : u = 1
    · subst u
      have : Nonempty (Torsion (X 1) r) := ⟨⟨1, one_pow _⟩⟩
      rw [Nat.card_unique]
      simp [h]
    let q := u.minFac
    have hq : q.Prime := Nat.minFac_prime h1
    have hd : q ∣ u := Nat.minFac_dvd _
    obtain ⟨hc, hn, he⟩ := prime_step hu hq hd
    have ht := torsion_mul hc r
    rw [Nat.mul_div_cancel' hd, torsion_prime hr hq,
      ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hu.ne_zero) hq.one_lt)
        (hu.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))] at ht
    rw [ht]
    unfold h
    rw [he, Finset.filter_insert]
    by_cases hq' : r ∣ q-1
    · rw [ite_eq_left hq', ite_eq_left hq', Finset.card_insert_of_notMem
        (fun hh => hn (Finset.mem_filter.mp hh).1), pow_succ, mul_comm]
    · rw [ite_eq_right hq', ite_eq_right hq', one_mul]

theorem exact_units (ht : Squarefree t) (hu : Squarefree u) :
    Nat.card (Exact (X u) t) = H t u * t.totient := by
  have : NeZero u := ⟨hu.ne_zero⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h1 : t = 1
    · subst t
      have : Nonempty (Exact (X u) 1) := ⟨⟨1,orderOf_one⟩⟩
      have : Subsingleton (Exact (X u) 1) := ⟨fun x y => Subtype.ext
        ((orderOf_eq_one_iff.mp x.property).trans (orderOf_eq_one_iff.mp y.property).symm)⟩
      rw [Nat.card_unique]; simp [H]
    let r := t.minFac
    have hr : r.Prime := Nat.minFac_prime h1
    have hd : r ∣ t := Nat.minFac_dvd _
    have ht' := ht.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
    obtain ⟨hc, hn, he⟩ := prime_step ht hr hd
    have hm := exact_mul (A := X u) hr.ne_zero ht'.ne_zero hc
    have hp := Nat.totient_mul hc
    rw [Nat.mul_div_cancel' hd, Nat.totient_prime hr] at hp
    rw [Nat.mul_div_cancel' hd, exact_prime hr, torsion_card hr hu,
      ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero ht.ne_zero) hr.one_lt) ht'] at hm
    have : Fact r.Prime := ⟨hr⟩
    rw [hm, hp, H, H, he, Finset.prod_insert hn, ← lines_card,
      ← lines_exact r (h r u)]
    ac_rfl

theorem images_card (ht : Squarefree t) (hu : Squarefree u) :
    Nat.card (Images (X u) t) = H t u := by
  have : NeZero u := ⟨hu.ne_zero⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero))
  rw [← exact_generators _ ht, exact_units ht hu]

end Hoelder
