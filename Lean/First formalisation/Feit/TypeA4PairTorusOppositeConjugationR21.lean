import Feit.TypeA4PairTorusRootConjugationR21
import Feit.TypeA4PairOppositeRootParametersR21

/-! Root negation transports the proved torus conjugation to the actual
opposite-root hom on the SAME matrix carrier. Inverse weights follow from
the original lattice character; no opposite-root compatibility is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusOppositeConjugationR21
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairOppositeRootParametersR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem unitNegation_torus (t : glued →+ Additive kˣ) :
    unitNegation k (torusUnit k t) = torusUnit k (-t) := by
  apply Units.ext
  change (Matrix.diagonal (fun a => (weight k t a).val)).submatrix
    indexNegation.symm indexNegation.symm =
      Matrix.diagonal (fun a => (weight k (-t) a).val)
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext a
  rcases a with j | r
  · rfl
  · change (t (negative r).val).toMul.val = ((-t) r.val).toMul.val
    rw [character_negative]
    rfl

theorem unitNegation_rootHom (i : Fin 8) (s : k) :
    unitNegation k (rootHom k i (Multiplicative.ofAdd s)) =
      oppositeRootHom k i (Multiplicative.ofAdd s) := rfl

theorem torus_oppositeRootHom_commutation
    (t : glued →+ Additive kˣ) (i : Fin 8) (s : k) :
    torusUnit k t * oppositeRootHom k i (Multiplicative.ofAdd s) =
      oppositeRootHom k i
        (Multiplicative.ofAdd (((t (basisRoot i).val).toMul⁻¹).val * s)) *
          torusUnit k t := by
  have h := congrArg (unitNegation k) (torus_rootHom_commutation k (-t) i s)
  have ht : torusUnit k (- -t) = torusUnit k t :=
    congrArg (torusUnit k) (neg_neg t)
  have hq : ((-t) (basisRoot i).val).toMul.val =
      ((t (basisRoot i).val).toMul⁻¹).val := rfl
  simp only [map_mul, unitNegation_torus, unitNegation_rootHom] at h
  rw [ht, hq] at h
  exact h

theorem torus_oppositeRootHom_conjugation
    (t : glued →+ Additive kˣ) (i : Fin 8) (s : k) :
    torusUnit k t * oppositeRootHom k i (Multiplicative.ofAdd s) *
        (torusUnit k t)⁻¹ =
      oppositeRootHom k i
        (Multiplicative.ofAdd (((t (basisRoot i).val).toMul⁻¹).val * s)) := by
  rw [torus_oppositeRootHom_commutation, mul_inv_cancel_right]

end Feit.TypeA4PairTorusOppositeConjugationR21
