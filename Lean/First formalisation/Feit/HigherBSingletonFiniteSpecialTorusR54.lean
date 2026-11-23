import Feit.HigherBSingletonSpecialTorusR54
import Feit.TrialityUnipotentOddDescentR33

/-! Finite descent of the SAME singleton quadratic evaluation torus.
An actual inclusion of its quadratic fixed field in k is structural data.
The evaluation matrix entries prove descent; no fixed conjugator, covariance,
norm, matched pair, or character-source outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonFiniteSpecialTorusR54
open Matrix FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
open FiniteFrobeniusFixedFieldR6 FiniteFrobeniusRegularDiagonalizationR7
open scoped MatrixGroups

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (j : field F L 2 →+* k)
  (hj : ∀ x : field F L 2, algebraMap k L (j x) = (x : L))

include j hj in
private theorem evaluation_fixed :
    coefficients (qFrobeniusEquiv k L) (conjugator F L 2 (by decide)) =
      conjugator F L 2 (by decide) := by
  apply Units.ext
  ext a b
  change qFrobeniusEquiv k L ((conjugator F L 2 (by decide)).val a b) = _
  rw [qFrobeniusEquiv_apply, conjugator_entry]
  apply (pow_card_eq_iff_range (algebraMap k L) _).mpr
  refine ⟨j ((basis F L 2 (by decide) b) ^ (Nat.card F ^ a.val)), ?_⟩
  rw [hj]
  rfl

include j hj in
theorem exists_finite_primal :
    ∃ P : GL (Fin 2) k,
      unitEmbedding (algebraMap k L) P = primalConjugator F L 2 (by decide) := by
  apply (fixed_iff_exists_unit (algebraMap k L) (qFrobeniusEquiv k L)
    (qFrobeniusEquiv_apply k L) _).mp
  change coefficients (qFrobeniusEquiv k L) ((conjugator F L 2 (by decide))⁻¹) = _
  rw [map_inv, evaluation_fixed F L k j hj]
  rfl

/-- The unique finite matrix whose literal coefficient image is the old P. -/
def finitePrimal : GL (Fin 2) k :=
  Classical.choose (exists_finite_primal F L k j hj)

theorem finitePrimal_map :
    unitEmbedding (algebraMap k L) (finitePrimal F L k j hj) =
      primalConjugator F L 2 (by decide) :=
  Classical.choose_spec (exists_finite_primal F L k j hj)

def torusGL : kˣ × kˣ →* GL (Fin 2) k :=
  (MulAut.conj (finitePrimal F L k j hj)).toMonoidHom.comp
    SplitMatrixNormCarrier.diagonalHom

theorem torusGL_injective : Function.Injective (torusGL F L k j hj) :=
  (MulAut.conj (finitePrimal F L k j hj)).injective.comp
    SplitMatrixNormCarrier.diagonal_injective

theorem torusGL_map (z : kˣ × kˣ) :
    unitEmbedding (algebraMap k L) (torusGL F L k j hj z) =
      HigherBSingletonRegularSplitTorusR54.torusGL F L
        (Units.map (algebraMap k L).toMonoidHom z.1,
         Units.map (algebraMap k L).toMonoidHom z.2) := by
  change unitEmbedding (algebraMap k L)
      (finitePrimal F L k j hj * SplitMatrixNormCarrier.diagonalHom z *
        (finitePrimal F L k j hj)⁻¹) =
    primalConjugator F L 2 (by decide) * SplitMatrixNormCarrier.diagonalHom
      (Units.map (algebraMap k L).toMonoidHom z.1,
       Units.map (algebraMap k L).toMonoidHom z.2) *
      (primalConjugator F L 2 (by decide))⁻¹
  rw [map_mul, map_mul, map_inv, finitePrimal_map]
  congr 1
  congr 1
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [unitEmbedding, SplitMatrixNormCarrier.diagonalHom,
      SplitMatrixNormCarrier.diagonalUnit, Matrix.diagonal_apply]

def torusSL : kˣ × kˣ →* SL(3, k) :=
  (HigherBSingletonSpecialTorusR54.correctSL k).comp (torusGL F L k j hj)

theorem torusSL_injective : Function.Injective (torusSL F L k j hj) :=
  (HigherBSingletonSpecialTorusR54.correctSL_injective k).comp
    (torusGL_injective F L k j hj)

theorem torusSL_map (z : kˣ × kˣ) :
    SpecialLinearGroup.map (algebraMap k L) (torusSL F L k j hj z) =
      HigherBSingletonSpecialTorusR54.torusSL F L
        (Units.map (algebraMap k L).toMonoidHom z.1,
         Units.map (algebraMap k L).toMonoidHom z.2) := by
  change SpecialLinearGroup.map (algebraMap k L)
      (HigherBSingletonSpecialTorusR54.correctSL k (torusGL F L k j hj z)) = _
  rw [HigherBSingletonSpecialTorusR54.correctSL_natural]
  exact congrArg (HigherBSingletonSpecialTorusR54.correctSL L)
    (torusGL_map F L k j hj z)

def basePair (d : (field F L 2)ˣ) : kˣ × kˣ :=
  let a := Units.map j.toMonoidHom d
  (a, a ^ Nat.card F)

include hj in
theorem basePair_map (d : (field F L 2)ˣ) :
    (Units.map (algebraMap k L).toMonoidHom (basePair F L k j d).1,
     Units.map (algebraMap k L).toMonoidHom (basePair F L k j d).2) =
      HigherBSingletonRegularSplitTorusR54.basePair F L d := by
  have hu : Units.map (algebraMap k L).toMonoidHom (Units.map j.toMonoidHom d) =
      Units.map (field F L 2).subtype.toMonoidHom d := by
    apply Units.ext
    exact hj d
  apply Prod.ext
  · exact hu
  · change Units.map (algebraMap k L).toMonoidHom
        ((Units.map j.toMonoidHom d) ^ Nat.card F) = _
    rw [map_pow, hu]
    rfl

/-- The original prime-field model included through the same quadratic field. -/
def primeMap : F →+* k := j.comp (algebraMap F (field F L 2))

theorem basePair_original (d : (field F L 2)ˣ) :
    torusSL F L k j hj (basePair F L k j d) =
      SpecialLinearGroup.map (primeMap F L k j)
        (E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)) d) := by
  apply TrialityUnipotentOddDescentR33.slMap_injective (algebraMap k L)
  rw [torusSL_map, basePair_map F L k j hj,
    HigherBSingletonSpecialTorusR54.basePair_original]
  apply Subtype.ext
  ext a b
  change algebraMap F L _ = algebraMap k L (j (algebraMap F (field F L 2) _))
  exact (hj (algebraMap F (field F L 2)
    ((E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)) d) a b))).symm

theorem commutes_original (z : kˣ × kˣ) (d : (field F L 2)ˣ) :
    Commute (torusSL F L k j hj z)
      (SpecialLinearGroup.map (primeMap F L k j)
        (E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)) d)) := by
  rw [← basePair_original F L k j hj]
  exact (Commute.all z (basePair F L k j d)).map (torusSL F L k j hj)

theorem commutes_third (z : kˣ × kˣ) (t : kˣ) :
    Commute (SpecialLinearGroup.toGL (torusSL F L k j hj z))
      (OddOrthogonalThirdTorusR34.third t) :=
  HigherBSingletonSpecialTorusR54.correctSL_commutes_third k
    (torusGL F L k j hj z) t

variable [Algebra F k] [Algebra.IsAlgebraic F k]

theorem coefficient_frobenius (z : kˣ × kˣ) :
    SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom
      (torusSL F L k j hj z) =
        torusSL F L k j hj (z.2 ^ Nat.card F, z.1 ^ Nat.card F) := by
  have hmap (M : SL(3, k)) :
      SpecialLinearGroup.map (algebraMap k L)
        (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M) =
      SpecialLinearGroup.map (qFrobeniusEquiv F L).toRingHom
        (SpecialLinearGroup.map (algebraMap k L) M) := by
    apply Subtype.ext
    ext a b
    change algebraMap k L (qFrobeniusEquiv F k (M a b)) =
      qFrobeniusEquiv F L (algebraMap k L (M a b))
    simp only [qFrobeniusEquiv_apply, map_pow]
  apply TrialityUnipotentOddDescentR33.slMap_injective (algebraMap k L)
  rw [hmap, torusSL_map, HigherBSingletonSpecialTorusR54.coefficient_frobenius,
    torusSL_map]
  simp only [map_pow]

end Feit.HigherBSingletonFiniteSpecialTorusR54
