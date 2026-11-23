import Feit.E6RankOneComponentBranchR44
import Feit.StandardMatrixProductCornerR2
import Feit.ScalarEndomorphismAbsoluteIrreducibilityR2

/-! Absolute irreducibility of the SAME literal range of a chosen standard
matrix idempotent in the supplied split E6 component. The standard matrix
compression and original literal range-corner APIs are reused. No arbitrary
primitive conjugacy, irreducibility premise or constituent dictionary is used. -/
noncomputable section
namespace Feit.E6SplitMatrixAbsoluteRangeR44
open Representation
open StandardMatrixProductCornerR2 RepresentationLiteralRangeCornerR14

variable {K G V A n : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (S : A ≃ₐ[K] Matrix n n K) (j : n)

def standardIdempotent : A := S.symm (diagonalUnit j)

theorem image_idempotent : IsIdempotentElem (alpha (standardIdempotent S j)) := by
  change alpha (S.symm (diagonalUnit j)) * alpha (S.symm (diagonalUnit j)) = _
  rw [← map_mul, ← map_mul, (diagonalUnit_idempotent (K := K) j).eq]
  rfl

theorem image_ne_zero : alpha (standardIdempotent S j) ≠ 0 := by
  intro hz
  have hA : standardIdempotent S j = 0 := alpha.injective (hz.trans alpha.map_zero.symm)
  have hM : diagonalUnit (K := K) j = 0 := by
    simpa [standardIdempotent] using congrArg S hA
  have h := congrArg (fun x : Matrix n n K => x j j) hM
  simpa [diagonalUnit, Matrix.single] using h

theorem image_compress (x : IntertwiningMap rho rho) :
    alpha (standardIdempotent S j) * x * alpha (standardIdempotent S j) =
      (S (alpha.symm x) j j) • alpha (standardIdempotent S j) := by
  let F : Matrix n n K ≃ₐ[K] IntertwiningMap rho rho := S.symm.trans alpha
  have h := congrArg F (diagonalUnit_compress j (S (alpha.symm x)))
  simpa only [map_mul, map_smul, AlgEquiv.trans_apply, S.symm_apply_apply,
    alpha.apply_symm_apply, F, standardIdempotent] using h

theorem literal_range_scalar :
    ∀ f : IntertwiningMap (alpha (standardIdempotent S j)).range.toRepresentation
      (alpha (standardIdempotent S j)).range.toRepresentation,
      ∃ a : K, f = a • 1 := by
  intro f
  let he := image_idempotent rho alpha S j
  let T := cornerEquiv rho (alpha (standardIdempotent S j)) he
  obtain ⟨x, hx⟩ := (T f).property
  have hv : (T f).val = (S (alpha.symm x) j j) • alpha (standardIdempotent S j) :=
    hx.symm.trans (image_compress rho alpha S j x)
  have ht : T f = scalarCorner (ρ := rho) (e := alpha (standardIdempotent S j))
      (he := he) (S (alpha.symm x) j j) := Subtype.ext hv
  refine ⟨S (alpha.symm x) j j, ?_⟩
  calc
    f = T.symm (T f) := (T.symm_apply_apply f).symm
    _ = _ := (congrArg T.symm ht).trans
      (cornerEquiv_symm_scalar rho (alpha (standardIdempotent S j)) he _)

variable [CharZero K] [Finite G]

theorem range_absolutely_irreducible (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L)
      (alpha (standardIdempotent S j)).range.toRepresentation) := by
  letI : Nontrivial (alpha (standardIdempotent S j)).range := by
    change Nontrivial (LinearMap.range (alpha (standardIdempotent S j)).toLinearMap)
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro hz
    have hzero : (alpha (standardIdempotent S j)).toLinearMap = 0 :=
      LinearMap.range_eq_bot.mp hz
    exact image_ne_zero rho alpha S j (IntertwiningMap.ext hzero)
  exact ScalarEndomorphismAbsoluteIrreducibilityR2.absolutely_irreducible_of_scalar_endomorphisms
    L _ (literal_range_scalar rho alpha S j)

/-- Any actual extension of this same restricted action remains irreducible
after every field extension. The extension need not be a finite group. -/
theorem extension_absolutely_irreducible {H : Type*} [Group H]
    (tau : Representation K H (LinearMap.range (alpha (standardIdempotent S j)).toLinearMap))
    (i : G →* H) (hi : tau.comp i = (alpha (standardIdempotent S j)).range.toRepresentation)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L) tau) := by
  have hbase : (IntegralReduction.baseChange (k := L) tau).comp i =
      IntegralReduction.baseChange (k := L)
        (alpha (standardIdempotent S j)).range.toRepresentation := by
    rw [← IntegralReduction.baseChange_comp, hi]
    rfl
  have hir := range_absolutely_irreducible rho alpha S j L
  letI : Representation.IsIrreducible ((IntegralReduction.baseChange (k := L) tau).comp i) :=
    hbase.symm ▸ hir
  exact WreathTensor.irreducible_of_comp _ i

end Feit.E6SplitMatrixAbsoluteRangeR44
