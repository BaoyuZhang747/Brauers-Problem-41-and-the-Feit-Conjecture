import Feit.PermutationMatrixAutomorphismsR7
import Feit.StandardLinearFixedActionsR6

/-! The actual optional graph followed by coefficient-field word, its
literal matrix reindexing and its fixed permutation units. No source,
character, subgroup-normalization or Lang hypothesis is involved. -/

noncomputable section
namespace Feit.MatrixGraphFieldWordR7
open Matrix MatrixGraphFrobeniusR3 PermutationMatrixAutomorphismsR7
open MatrixPermutationConjugationR3

variable (I : Type*) [Fintype I] [DecidableEq I]
  (L : Type*) [Field L]

def word (b : Bool) (sigma : L ≃+* L) : MulAut (GeneralLinearGroup I L) :=
  if b then inverseTranspose * coefficients sigma else coefficients sigma

theorem word_false (sigma : L ≃+* L) : word I L false sigma=coefficients sigma := rfl
theorem word_true (sigma : L ≃+* L) :
    word I L true sigma=inverseTranspose*coefficients sigma := rfl

theorem word_permutation (b : Bool) (sigma : L ≃+* L) (u : Equiv.Perm I) :
    word I L b sigma (permutationUnit L u)=permutationUnit L u := by
  cases b
  · exact coefficients_permutation L sigma u
  · change inverseTranspose (coefficients sigma (permutationUnit L u))=_
    rw [coefficients_permutation,inverseTranspose_permutation]

theorem word_reindex {J : Type*} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (b : Bool) (sigma : L ≃+* L) (g : GeneralLinearGroup I L) :
    word J L b sigma (Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv g)=
      Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv (word I L b sigma g) := by
  cases b
  · exact reindex_coefficients L e sigma g
  · change inverseTranspose (coefficients sigma
        (Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv g))=_
    rw [reindex_coefficients,reindex_inverseTranspose]
    rfl

theorem word_coefficients_commute (tau sigma : L ≃+* L)
    (hs : Function.Commute tau sigma) :
    Function.Commute (coefficients tau : MulAut (GeneralLinearGroup I L)) (word I L false sigma) := by
  intro g
  apply Units.ext
  ext i j
  exact hs (g.val i j)

theorem word_commute_coefficients (tau sigma : L ≃+* L)
    (hs : Function.Commute tau sigma) (b : Bool) :
    Function.Commute (coefficients tau : MulAut (GeneralLinearGroup I L)) (word I L b sigma) := by
  cases b
  · exact word_coefficients_commute I L tau sigma hs
  · intro g
    apply Units.ext
    ext i j
    exact hs (g.inv j i)

theorem word_embedding (F : Type*) [Field F] (e : F →+* L)
    (b : Bool) (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (e x)=e (tau x)) (g : GeneralLinearGroup I F) :
    FiniteFieldFixedMatricesR3.unitEmbedding e (word I F b tau g)=
      word I L b sigma (FiniteFieldFixedMatricesR3.unitEmbedding e g) := by
  cases b
  · apply Units.ext
    ext i j
    exact (hs (g.val i j)).symm
  · apply Units.ext
    ext i j
    exact (hs (g.inv j i)).symm

end Feit.MatrixGraphFieldWordR7
