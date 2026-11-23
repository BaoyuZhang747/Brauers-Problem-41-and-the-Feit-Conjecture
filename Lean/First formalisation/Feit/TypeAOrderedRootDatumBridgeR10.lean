import Feit.TypeAOrderedStrictRootsR10
import Feit.TypeAProjectiveRootCharacterR10
import Feit.TypeAProductTorusR8

/-! WORK ONLY. The ordered radical roots are a subset of the genuine ambient
product root datum, whose coordinate weight is zero. The same factor and
ordered pair index the original SL root and its dual PGL root. The latter
character is the original coroot under the literal root-datum flip, evaluated
on the product with one scalar quotient per factor. These are actual matrix
root directions; generation and reduced subgroup recognition are not claimed.
No source875 or compact-support input is introduced. -/
noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedRootDatumBridgeR10
open Matrix TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
open TypeAOrderedStrictRootsR10
variable (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- Ordered roots of each strict radical inside the full ambient product roots. -/
def orderedRoots (u : J → I → ℤ) : Set (TypeAProductRootDatumR8.Roots J I (fun _=>0)) :=
  {a | u a.1 a.2.val.2<u a.1 a.2.val.1}

variable (A : Type) [CommRing A]

def rootPoint (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) (x : A) :
    J → SpecialLinearGroup I A :=
  rootTuple I A J a.1 a.2.val.1 a.2.val.2 a.2.property.1 x

theorem rootPoint_mem_iff (u : J → I → ℤ)
    (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) (x : A) :
    (∀q,rootPoint J I A a x q ∈ strictPointGroup I A (u q)) ↔
      a ∈ orderedRoots J I u ∨ x=0 :=
  rootTuple_mem_iff I A J u a.1 a.2.val.1 a.2.val.2 a.2.property.1 x

theorem nonzero_rootPoint_mem_iff (u : J → I → ℤ)
    (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) (x : A) (hx : x≠0) :
    (∀q,rootPoint J I A a x q ∈ strictPointGroup I A (u q)) ↔
      a ∈ orderedRoots J I u := by
  rw [rootPoint_mem_iff,or_iff_left hx]

variable (L : Type) [Field L]

def projectiveRootPoint (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) (x : L) :
    J → ProjGenLinGroup I L :=
  fun q=>ProjGenLinGroup.mk (SpecialLinearGroup.toGL (rootPoint J I L a x q))

theorem projectiveRootPoint_mem (u : J → I → ℤ)
    (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) (ha : a ∈ orderedRoots J I u)
    (x : L) : projectiveRootPoint J I L a x ∈
      TypeAOrderedDualRadicalsR10.productStrict I L J u :=
  projective_rootTuple_mem I L J u a.1 a.2.val.1 a.2.val.2 a.2.property.1 ha x

/-- The actual flip retains the complete ambient product root label. -/
theorem dual_root_eq_coroot (i₀ : I)
    (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) :
    (TypeAProductRootDatumR8.projectiveDatum J I i₀ (fun _=>0)).root a=
      (TypeAProductRootDatumR8.specialDatum J I i₀ (fun _=>0)).coroot a := rfl

/-- Product evaluation extracts precisely the original coroot in its own factor. -/
theorem dual_root_evaluation (i₀ : I) (t : J → ProjectiveDiagonal I Lˣ)
    (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) :
    TypeAProductTorusR8.projectiveEvaluationEquiv J I Lˣ i₀ t
      ((TypeAProductRootDatumR8.projectiveDatum J I i₀ (fun _=>0)).root a)=
        (projectiveEvaluation I Lˣ (t a.1)).toAdd (coroot I a.2.val.1 a.2.val.2) := by
  change (∑q,(projectiveEvaluation I Lˣ (t q)).toAdd
    ((Pi.single a.1 (coroot I a.2.val.1 a.2.val.2) : J → Cocharacter I) q))=_
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro q _ hq
    simp [Pi.single_apply,hq,Ne.symm hq]
  · simp

/-- Literal product conjugation is governed by the root of the dual datum. -/
theorem projectiveRootPoint_character (i₀ : I) (t : J → ProjectiveDiagonal I Lˣ)
    (a : TypeAProductRootDatumR8.Roots J I (fun _=>0)) (x : L) :
    (fun q=>TypeAProjectiveDiagonalEmbeddingR8.embedding I L (t q)*
      projectiveRootPoint J I L a x q*
      (TypeAProjectiveDiagonalEmbeddingR8.embedding I L (t q))⁻¹)=
    projectiveRootPoint J I L a
      (((Additive.toMul (TypeAProductTorusR8.projectiveEvaluationEquiv J I Lˣ i₀ t
        ((TypeAProductRootDatumR8.projectiveDatum J I i₀ (fun _=>0)).root a)):Lˣ):L)*x) := by
  rw [dual_root_evaluation]
  funext q
  by_cases hq : q=a.1
  · subst q
    simpa only [projectiveRootPoint,rootPoint,rootTuple,if_pos rfl,ite_true] using
      TypeAProjectiveRootCharacterR10.projective_root_character I L (t a.1)
        a.2.val.1 a.2.val.2 a.2.property.1 x
  · simp [projectiveRootPoint,rootPoint,rootTuple,hq]

end Feit.TypeAOrderedRootDatumBridgeR10
