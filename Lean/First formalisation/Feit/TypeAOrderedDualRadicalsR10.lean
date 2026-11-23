import Feit.GeneralLinearWeightedTriangularR6
import Feit.ProjectiveBlockFixedQuotientR7

/-! WORK ONLY. Concrete ordered projective strict subgroups and the point
inclusions needed in the BDR comparison domain. Strict subgroups retain
their ordered weights; only their common Levi uses the equality fibres.
The image of each subgroup is taken under the supplied ACTUAL dual point
automorphism, never inferred from the primal iterate recurrence.

These are statements about the full group of L-points, with L algebraically
closed in the intended application; they are not rational-fixed-point assertions. Root/coroot matching, reduced algebraic
subgroup recognition, product rational-series interpretation and fixed-C
cohomology remain separate. No BDR or published-input contract is asserted.
-/
noncomputable section
open Matrix
namespace Feit.TypeAOrderedDualRadicalsR10
open GeneralLinearWeightedTriangularR6 GeneralLinearWeightCentralizerR6
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]

def projectiveStrict (w : I → ℤ) : Subgroup (ProjGenLinGroup I L) :=
  (strictKernel I w L).map
    (ProjGenLinGroup.mk.comp (triangularGroup I w L).subtype)

theorem projectiveStrict_eq_one (w : I → ℤ) (x : ProjGenLinGroup I L)
    (hx : x ∈ projectiveStrict I L w)
    (hm : x ∈ (centralizer I w L).map ProjGenLinGroup.mk) : x=1 := by
  rcases hx with ⟨u,hu,rfl⟩
  change ProjGenLinGroup.mk u.val ∈ (centralizer I w L).map ProjGenLinGroup.mk at hm
  have hc : u.val ∈ centralizer I w L :=
    (ProjectiveBlockFixedQuotientR7.projective_block_iff I L w u.val).mp hm
  let c : centralizer I w L := ⟨u.val,hc⟩
  have he : GeneralLinearWeightedTriangularR6.inclusion I w L c=u := Subtype.ext rfl
  have hc1 : c=1 := by
    rw [←projection_inclusion I w L c,he]
    exact hu
  have hu1 : u.val=1 := congrArg Subtype.val hc1
  change ProjGenLinGroup.mk u.val=1
  rw [hu1,map_one]

theorem projectiveStrict_eq_one_of_blocks (w u : I → ℤ)
    (hu : ∀i j, u i=u j ↔ w i=w j) (x : ProjGenLinGroup I L)
    (hx : x ∈ projectiveStrict I L u)
    (hm : x ∈ (centralizer I w L).map ProjGenLinGroup.mk) : x=1 := by
  apply projectiveStrict_eq_one I L u x hx
  rcases hm with ⟨g,hg,hgx⟩
  refine ⟨g,?_,hgx⟩
  apply (mem_centralizer I u L g).mpr
  intro i j hij
  exact (mem_centralizer I w L g).mp hg i j (fun h=>hij ((hu i j).mpr h))

variable (J : Type)

def productStrict (u : J → I → ℤ) : Subgroup (J → ProjGenLinGroup I L) where
  carrier g := ∀j, g j ∈ projectiveStrict I L (u j)
  one_mem' j := (projectiveStrict I L (u j)).one_mem
  mul_mem' := by intro a b ha hb j; exact (projectiveStrict I L (u j)).mul_mem (ha j) (hb j)
  inv_mem' := by intro a ha j; exact (projectiveStrict I L (u j)).inv_mem (ha j)

def productLevi (w : I → ℤ) : Subgroup (J → ProjGenLinGroup I L) where
  carrier g := ∀j, g j ∈ (centralizer I w L).map ProjGenLinGroup.mk
  one_mem' j := ((centralizer I w L).map ProjGenLinGroup.mk).one_mem
  mul_mem' := by intro a b ha hb j; exact ((centralizer I w L).map ProjGenLinGroup.mk).mul_mem (ha j) (hb j)
  inv_mem' := by intro a ha j; exact ((centralizer I w L).map ProjGenLinGroup.mk).inv_mem (ha j)

theorem productStrict_eq_one (w : I → ℤ) (u : J → I → ℤ)
    (hu : ∀j i l, u j i=u j l ↔ w i=w l) (g : J → ProjGenLinGroup I L)
    (hg : g ∈ productStrict I L J u) (hm : g ∈ productLevi I L J w) : g=1 := by
  funext j
  exact projectiveStrict_eq_one_of_blocks I L w (u j) (hu j) (g j) (hg j) (hm j)

theorem commuting_strict_eq_one (w : I → ℤ) (u : J → I → ℤ)
    (hu : ∀j i l, u j i=u j l ↔ w i=w l) (s : J → ProjGenLinGroup I L)
    (hcentral : ∀g, Commute g s → g ∈ productLevi I L J w)
    (g : J → ProjGenLinGroup I L) (hg : g ∈ productStrict I L J u)
    (hgs : Commute g s) : g=1 :=
  productStrict_eq_one I L J w u hu g hg (hcentral g hgs)

/-- Literal two centralizer inclusions, with images under the actual dual map.
This is only their full-field point-group form, not a BDR applicability claim. -/
theorem two_centralizer_inclusions (w : I → ℤ) (u : J → I → ℤ)
    (hu : ∀j i l, u j i=u j l ↔ w i=w l) (s : J → ProjGenLinGroup I L)
    (hcentral : ∀g, Commute g s → g ∈ productLevi I L J w)
    (Fdual : MulAut (J → ProjGenLinGroup I L)) :
    (∀g, g ∈ productStrict I L J (fun _=>w) →
      g ∈ (productStrict I L J (fun _=>w)).map Fdual.toMonoidHom →
      Commute g s → g ∈ productStrict I L J u) ∧
    (∀g, g ∈ productStrict I L J u →
      g ∈ (productStrict I L J u).map Fdual.toMonoidHom →
      Commute g s → g ∈ (productStrict I L J (fun _=>w)).map Fdual.toMonoidHom) := by
  constructor
  · intro g hg _ hgs
    have he := commuting_strict_eq_one I L J w (fun _=>w) (fun _ _ _=>Iff.rfl)
      s hcentral g hg hgs
    rw [he]
    exact (productStrict I L J u).one_mem
  · intro g hg _ hgs
    have he := commuting_strict_eq_one I L J w u hu s hcentral g hg hgs
    rw [he]
    exact ((productStrict I L J (fun _=>w)).map Fdual.toMonoidHom).one_mem

end Feit.TypeAOrderedDualRadicalsR10
