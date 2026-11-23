import Feit.HigherBSingletonRegularSplitTorusR54
import Feit.E7DiagonalPrimeLeviR44
import Feit.OddOrthogonalThirdTorusR34

/-! The same singleton quadratic regular torus, corrected into the original
SL3 factor. Coefficient naturality, its prescribed prime-field point and the
actual swapped Frobenius equation are derived on this literal matrix model.
The third torus commutes with this block. Finite descent, the original ambient
embedding, and the later norm-lift/return construction remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonSpecialTorusR54
open Matrix FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
open FiniteFrobeniusFixedFieldR6
open scoped MatrixGroups

variable (F : Type) [Field F]

/-- The actual two-by-one determinant correction in standard SL3 coordinates. -/
def correctSL : GL (Fin 2) F →* SL(3, F) :=
  (StandardLinearCharacterCoordinatesR3.specialReindex F finSumFinEquiv).toMonoidHom.comp
    MatrixNormCarrier.correctedHom

theorem correctSL_injective : Function.Injective (correctSL F) :=
  (StandardLinearCharacterCoordinatesR3.specialReindex F finSumFinEquiv).injective.comp
    MatrixNormCarrier.corrected_injective

private theorem correctSL_matrix (g : GL (Fin 2) F) :
    (correctSL F g : Matrix (Fin 3) (Fin 3) F) =
      !![g 0 0, g 0 1, 0; g 1 0, g 1 1, 0;
        0, 0, ((GeneralLinearGroup.det g)⁻¹ : Fˣ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Coefficient transport preserves this very correction and reindexing. -/
theorem correctSL_natural {L : Type} [Field L] (e : F →+* L) (g : GL (Fin 2) F) :
    SpecialLinearGroup.map e (correctSL F g) =
      correctSL L (GeneralLinearGroup.map e g) := by
  apply Subtype.ext
  change (correctSL F g : Matrix (Fin 3) (Fin 3) F).map e =
    (correctSL L (GeneralLinearGroup.map e g) : Matrix (Fin 3) (Fin 3) L)
  rw [correctSL_matrix, correctSL_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, GeneralLinearGroup.map]
  exact e.map_det _

theorem correctSL_commutes_third (g : GL (Fin 2) F) (t : Fˣ) :
    Commute (SpecialLinearGroup.toGL (correctSL F g))
      (OddOrthogonalThirdTorusR34.third t) := by
  change SpecialLinearGroup.toGL (correctSL F g) * OddOrthogonalThirdTorusR34.third t =
    OddOrthogonalThirdTorusR34.third t * SpecialLinearGroup.toGL (correctSL F g)
  apply Units.ext
  change (correctSL F g : Matrix (Fin 3) (Fin 3) F) *
      (OddOrthogonalThirdTorusR34.third t : Matrix (Fin 3) (Fin 3) F) =
    (OddOrthogonalThirdTorusR34.third t : Matrix (Fin 3) (Fin 3) F) *
      (correctSL F g : Matrix (Fin 3) (Fin 3) F)
  have hthird : (OddOrthogonalThirdTorusR34.third t : Matrix (Fin 3) (Fin 3) F) =
      !![1, 0, 0; 0, 1, 0; 0, 0, (t : F)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [correctSL_matrix, hthird]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

variable (L : Type) [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]

def torusSL : Lˣ × Lˣ →* SL(3, L) :=
  (correctSL L).comp (HigherBSingletonRegularSplitTorusR54.torusGL F L)

theorem torusSL_injective : Function.Injective (torusSL F L) :=
  (correctSL_injective L).comp
    (HigherBSingletonRegularSplitTorusR54.torusGL_injective F L)

theorem basePair_original (d : (field F L 2)ˣ) :
    torusSL F L (HigherBSingletonRegularSplitTorusR54.basePair F L d) =
      SpecialLinearGroup.map (algebraMap F L)
        (E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)) d) := by
  change correctSL L
      (HigherBSingletonRegularSplitTorusR54.torusGL F L
        (HigherBSingletonRegularSplitTorusR54.basePair F L d)) = _
  rw [HigherBSingletonRegularSplitTorusR54.basePair_regular]
  exact (correctSL_natural F (algebraMap F L)
    (FiniteFieldMatrixCarrier.regular (basis F L 2 (by decide)) d)).symm

theorem coefficient_frobenius (z : Lˣ × Lˣ) :
    SpecialLinearGroup.map (qFrobeniusEquiv F L).toRingHom (torusSL F L z) =
      torusSL F L (z.2 ^ Nat.card F, z.1 ^ Nat.card F) := by
  change SpecialLinearGroup.map (qFrobeniusEquiv F L).toRingHom
      (correctSL L (HigherBSingletonRegularSplitTorusR54.torusGL F L z)) = _
  rw [correctSL_natural]
  exact congrArg (correctSL L)
    (HigherBSingletonRegularSplitTorusR54.coefficient_frobenius F L z)

theorem commutes_original (z : Lˣ × Lˣ) (d : (field F L 2)ˣ) :
    Commute (torusSL F L z)
      (SpecialLinearGroup.map (algebraMap F L)
        (E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)) d)) := by
  rw [← basePair_original]
  exact (Commute.all z (HigherBSingletonRegularSplitTorusR54.basePair F L d)).map
    (torusSL F L)

theorem commutes_third (z : Lˣ × Lˣ) (t : Lˣ) :
    Commute (SpecialLinearGroup.toGL (torusSL F L z))
      (OddOrthogonalThirdTorusR34.third t) :=
  correctSL_commutes_third L (HigherBSingletonRegularSplitTorusR54.torusGL F L z) t

end Feit.HigherBSingletonSpecialTorusR54
