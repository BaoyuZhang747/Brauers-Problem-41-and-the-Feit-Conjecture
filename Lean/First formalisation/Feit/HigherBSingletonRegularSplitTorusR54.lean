import Feit.FiniteRegularFrobeniusCocycleR7
import Feit.GeometricSourceLinearTorusPairR7
import Feit.SplitMatrixNormCarrier

/-! The singleton's actual quadratic regular torus in its original basis.
The retained evaluation matrix constructs the diagonalizing matrix; its
proved Frobenius cocycle gives the literal swapped-power action. Neither
a conjugator nor the desired field-action equation is supplied as data.
Finite-field descent, determinant correction and the ambient actor are
separate original applications of this same constructed torus. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonRegularSplitTorusR54
open Matrix FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
open FiniteFrobeniusFixedFieldR6 FiniteFrobeniusRegularDiagonalizationR7
open MatrixPermutationConjugationR3 FiniteMatrixPrimaryOrbitsR3
open FiniteFrobeniusPowerTransformR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- The original degree-two evaluation basis, with literal diagonal parameters. -/
def torusGL : Lˣ × Lˣ →* GL (Fin 2) L :=
  (MulAut.conj (primalConjugator F L 2 (by decide))).toMonoidHom.comp
    SplitMatrixNormCarrier.diagonalHom

theorem torusGL_injective : Function.Injective (torusGL F L) :=
  (MulAut.conj (primalConjugator F L 2 (by decide))).injective.comp
    SplitMatrixNormCarrier.diagonal_injective

/-- The two genuine embeddings of the SAME quadratic-field element. -/
def basePair (d : (field F L 2)ˣ) : Lˣ × Lˣ :=
  let a := Units.map (field F L 2).subtype.toMonoidHom d
  (a, a ^ Nat.card F)

theorem basePair_regular (d : (field F L 2)ˣ) :
    torusGL F L (basePair F L d) =
      unitEmbedding (algebraMap F L)
        (FiniteFieldMatrixCarrier.regular (basis F L 2 (by decide)) d) := by
  have ht : (fun j : Fin 2 => (scalarFrobenius F L)^[j.val]
      (unitsEquiv F L 2 d).val) =
      ![(basePair F L d).1, (basePair F L d).2] := by
    funext j
    fin_cases j
    · rfl
    · change scalarFrobenius F L _ = _ ^ Nat.card F
      exact linear_apply F L _
  have h := embedding_diagonal F L 2 (by decide) (unitsEquiv F L 2 d)
  rw [ht] at h
  change _ = torusGL F L (basePair F L d) at h
  simpa only [FiniteFrobeniusRegularCarrierR6.embedding, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using h.symm

/-- The actual prime-field coefficient action swaps the two eigenvalues. -/
theorem coefficient_frobenius (z : Lˣ × Lˣ) :
    coefficients (qFrobeniusEquiv F L) (torusGL F L z) =
      torusGL F L (z.2 ^ Nat.card F, z.1 ^ Nat.card F) := by
  have hP : coefficients (qFrobeniusEquiv F L)
      (primalConjugator F L 2 (by decide)) =
      primalConjugator F L 2 (by decide) * permutationUnit L (finRotate 2) := by
    have h := congrArg (fun x => primalConjugator F L 2 (by decide) * x)
      (FiniteRegularFrobeniusCocycleR7.primal_cocycle F L 2 (by decide))
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h
  have hs0 : (finRotate 2).symm (0 : Fin 2) = 1 := by decide
  have hs1 : (finRotate 2).symm (1 : Fin 2) = 0 := by decide
  have ht : ClassicalBlockRationalDLInterfaceR7.diagonalFrobenius F L 2
      (finRotate 2) false ![z.1, z.2] = ![z.2 ^ Nat.card F, z.1 ^ Nat.card F] := by
    funext j
    fin_cases j
    · change Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv
        (![z.1, z.2] ((finRotate 2).symm 0)) = z.2 ^ Nat.card F
      rw [hs0]
      exact linear_apply F L z.2
    · change Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv
        (![z.1, z.2] ((finRotate 2).symm 1)) = z.1 ^ Nat.card F
      rw [hs1]
      exact linear_apply F L z.1
  have h := GeometricSourceLinearTorusPairR7.coefficient_torus_equation
    F L 2 (finRotate 2) (primalConjugator F L 2 (by decide)) hP ![z.1, z.2]
  rw [ht] at h
  exact h

/-- Every point of this SAME split torus centralizes the original regular d. -/
theorem commutes_regular (z : Lˣ × Lˣ) (d : (field F L 2)ˣ) :
    Commute (torusGL F L z)
      (unitEmbedding (algebraMap F L)
        (FiniteFieldMatrixCarrier.regular (basis F L 2 (by decide)) d)) := by
  rw [← basePair_regular]
  exact (Commute.all z (basePair F L d)).map (torusGL F L)

end Feit.HigherBSingletonRegularSplitTorusR54
