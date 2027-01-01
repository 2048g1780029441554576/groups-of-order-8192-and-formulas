import Hoelder.Klassifikation

/-! Die Daten werden auf die Vertreter von Gruppen2048.Types übertragen.
Die Ordnung des Kerns teilt schon u. -/
noncomputable section
namespace Hoelder

structure SplitProjection (G : Type) [Group G] (u : ℕ) where
  proj : MulAut G →* X u
  sectionHom : X u →* MulAut G
  splits : ∀ y, proj (sectionHom y) = y
  abelian : IsMulCommutative proj.ker
  divides : Nat.card proj.ker ∣ u

variable {G U T : Type} [Group G] [CommGroup U] [Group T] [IsCyclic U] [Finite T]
  {f : T →* MulAut U} {u k : ℕ}

def transferProjection (hf : Faith f) (j : G ≃* U ⋊[f] T)
    (a : MulAut U ≃* X u) (hu : Nat.card U = u) : SplitProjection G u := by
  let e := MulAut.congr j
  let p := a.toMonoidHom.comp ((restrict hf).comp e.toMonoidHom)
  let s := e.symm.toMonoidHom.comp ((scalars f).comp a.symm.toMonoidHom)
  have he (x : MulAut G) (hx : x ∈ p.ker) : e x ∈ (restrict hf).ker := by
    exact MonoidHom.mem_ker.mpr (a.injective ((MonoidHom.mem_ker.mp hx).trans (map_one a).symm))
  refine ⟨p, s, ?_, ?_, ?_⟩
  · intro y
    change a (restrict hf (e (e.symm (scalars f (a.symm y))))) = y
    rw [MulEquiv.apply_symm_apply, restrict_split, MulEquiv.apply_symm_apply]
  · have := restrict_abelian hf
    apply IsMulCommutative.of_comm
    intro x y
    apply Subtype.ext
    apply e.injective
    simp only [Subgroup.coe_mul, map_mul]
    exact congrArg Subtype.val (isMulCommutative_iff.mp (restrict_abelian hf)
      ⟨_,he x.val x.property⟩ ⟨_,he y.val y.property⟩)
  · have hle : p.ker.map e.toMonoidHom ≤ (restrict hf).ker := by
      rintro _ ⟨x,hx,rfl⟩
      exact he x hx
    rw [Nat.card_congr (e.subgroupMap p.ker).toEquiv]
    exact (Subgroup.card_dvd_of_le hle).trans ((restrict_dvd hf).trans hu.dvd)

def modelProjection (hs : Squarefree k) (c : Codes k) :
    SplitProjection (Rep (squarefreeClassify hs c)) (k / c.1.val) := by
  have : NeZero (k / c.1.val) := ⟨(div_square hs c.1).ne_zero⟩
  exact transferProjection (chosen_faith hs c) (Classical.choice (model_rep hs c))
    (autX _) (cyc_card _)

/-- Vollständige Strukturdaten für jede quadratfreie Ordnung, auch für k=1. -/
def squarefreeData (hs : Squarefree k) : OddData k where
  classify := squarefreeClassify hs
  π c := (modelProjection hs c).proj
  abelian c := (modelProjection hs c).abelian
  divides c := (modelProjection hs c).divides.trans
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors c.1.property))
  sectionHom c := (modelProjection hs c).sectionHom
  splits c := (modelProjection hs c).splits

end Hoelder
