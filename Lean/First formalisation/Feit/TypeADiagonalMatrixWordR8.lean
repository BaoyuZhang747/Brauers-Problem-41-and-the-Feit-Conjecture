import Feit.TypeADiagonalFrobeniusR8
import Feit.TypeABlockMatrixRootsR8
import Feit.SpecialLinearPolynomialActionsR8

/-! The genuine TypeABlockMatrixRootsR8.diagonal torus word agrees with the actual polynomial
matrix operation over every test algebra. Signed powers encode the graph
involution; all Frobenius maps remain forward endomorphisms. -/
noncomputable section
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeADiagonalMatrixWordR8
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeABlockMatrixRootsR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (A : Type*) [CommRing A]

def diagonalHom : DiagonalSL I Aˣ→*SpecialLinearGroup I A where
  toFun := TypeABlockMatrixRootsR8.diagonal I A
  map_one' := by
    apply Subtype.ext
    exact Matrix.diagonal_one
  map_mul' t u := by
    apply Subtype.ext
    change Matrix.diagonal (fun i=>(t.val i:A)*(u.val i:A))=
      Matrix.diagonal (fun i=>(t.val i:A))*Matrix.diagonal (fun i=>(u.val i:A))
    exact (Matrix.diagonal_mul_diagonal _ _).symm

theorem graph_diagonal (t : DiagonalSL I Aˣ) :
    SpecialLinearCorrectedGraphR6.inverseTranspose I A (TypeABlockMatrixRootsR8.diagonal I A t)=
      TypeABlockMatrixRootsR8.diagonal I A t⁻¹ := by
  apply Subtype.ext
  change ((TypeABlockMatrixRootsR8.diagonal I A t)⁻¹).val.transpose=(TypeABlockMatrixRootsR8.diagonal I A t⁻¹).val
  have h := map_inv (diagonalHom I A) t
  change TypeABlockMatrixRootsR8.diagonal I A t⁻¹=(TypeABlockMatrixRootsR8.diagonal I A t)⁻¹ at h
  rw [←h]
  exact Matrix.diagonal_transpose _

theorem reindex_diagonal (e : Equiv.Perm I) (t : DiagonalSL I Aˣ) :
    SpecialLinearCorrectedGraphR6.reindex I A e (TypeABlockMatrixRootsR8.diagonal I A t)=
      TypeABlockMatrixRootsR8.diagonal I A (specialPointMap I e 1 Aˣ t) := by
  apply Subtype.ext
  ext i j
  simp [SpecialLinearCorrectedGraphR6.reindex,TypeABlockMatrixRootsR8.diagonal,Matrix.reindex_apply,
    Matrix.diagonal_apply,specialPointMap,e.symm.injective.eq_iff]

section Polynomial
universe u
variable (K : Type u) [Field K] (J : Type u) [Fintype J] [DecidableEq J]
variable (p : ℕ) [Fact p.Prime] [CharP K p]
variable (r : ℕ) (B : Type u) [CommRing B] [Algebra K B]

theorem power_diagonal (t : DiagonalSL J Bˣ) :
    SpecialLinearPolynomialActionsR8.power K J p r B (TypeABlockMatrixRootsR8.diagonal J B t)=
      TypeABlockMatrixRootsR8.diagonal J B (t^(p^r)) := by
  apply Subtype.ext
  ext i j
  rw [SpecialLinearPolynomialActionsR8.power_entry]
  by_cases hij : i=j
  · subst j
    simp [TypeABlockMatrixRootsR8.diagonal,Matrix.diagonal_apply]
  · simp [TypeABlockMatrixRootsR8.diagonal,Matrix.diagonal_apply,hij]
    exact zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)

theorem word_diagonal (b : Bool) (e : Equiv.Perm J) (t : DiagonalSL J Bˣ) :
    SpecialLinearCorrectedGraphR6.reindex J B e
      (if b then SpecialLinearCorrectedGraphR6.inverseTranspose J B
        (SpecialLinearPolynomialActionsR8.power K J p r B (TypeABlockMatrixRootsR8.diagonal J B t))
       else SpecialLinearPolynomialActionsR8.power K J p r B (TypeABlockMatrixRootsR8.diagonal J B t))=
    TypeABlockMatrixRootsR8.diagonal J B (specialPointMap J e
      (if b then -(p^r:ℤ) else (p^r:ℤ)) Bˣ t) := by
  rw [power_diagonal]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [reindex_diagonal]
    apply congrArg (TypeABlockMatrixRootsR8.diagonal J B)
    apply Subtype.ext
    funext i
    simp [specialPointMap]
    simp only [←Nat.cast_pow,zpow_natCast]
  · simp only [↓reduceIte]
    rw [graph_diagonal,reindex_diagonal]
    apply congrArg (TypeABlockMatrixRootsR8.diagonal J B)
    apply Subtype.ext
    funext i
    simp [specialPointMap]
    simp only [←Nat.cast_pow,zpow_natCast]

end Polynomial
end Feit.TypeADiagonalMatrixWordR8
