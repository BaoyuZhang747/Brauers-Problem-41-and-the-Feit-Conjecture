import Feit.SourceSingleStringFullGreenR6
import Feit.OrdinaryUniformActualLabelsR6
import Feit.SourceUniformCentralWeightR6

/-! The actual uniform a=1 selected beta at the original scalar element.
The ambient character is the fixed canonical full-Green character for the
same whole-unit psi and original lambda coset, pulled back to the original
centered coordinates. Its value is derived as beta(1) times the actual
degree-one pairing with the literal coset product. No primitive scalar or
character value is a premise. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUniformBetaCentralR6
open OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3 ActualSourceScalarLabelsR5
open FiniteDualOrbitPowersR3
open SourceSingleStringFullGreenR6 FullGreenScalarValuesR6 SourceUniformCentralWeightR6
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3
open CenteredUnitaryScalarCentralizerR3 DeterminantScalarTorusR5 FullGreenCharacterFormulaInputR4

theorem one_size (k : ℕ) : ∑ s : Fin 1, UniformStaircaseLengthsR2.lengths k 1 s = rank k 1 := by
  simp [UniformStaircaseLengthsR2.lengths, rank_eq]

theorem one_positive (k : ℕ) [NeZero k] (s : Fin 1) :
    0 < UniformStaircaseLengthsR2.lengths k 1 s := by
  have hs : s.val = 0 := by omega
  simpa [UniformStaircaseLengthsR2.lengths, hs] using NeZero.pos k

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)

theorem linear_uniformWeight (a : ℕ) (ha : 0 < a)
    (hstable : Stable (scalarFrobenius F L) k lam)
    (c : FiniteTorusCharacterFourierR3.fixedTorus (scalarFrobenius F L) 1) :
    linearWeight F L (rank k a) c (linearDualLabel F L p ψ k hkp lam a ha hstable) =
      (linearPairing F L p ψ 1 Nat.one_pos
        (uniformProduct F L p ψ (scalarFrobenius F L) k hkp lam a ha hstable) c : ℂ) := by
  exact centralWeight_uniform F L p ψ (scalarFrobenius F L) k hkp lam a ha hstable
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L) (linear_power_conditions F) c

theorem unitary_uniformWeight (a : ℕ) (ha : 0 < a)
    (hstable : Stable (inverseFrobenius F L) k lam)
    (c : FiniteTorusCharacterFourierR3.fixedTorus (inverseFrobenius F L) 1) :
    unitaryWeight F L (rank k a) c (unitaryDualLabel F L p ψ k hkp lam a ha hstable) =
      (unitaryPairing F L p ψ 1 Nat.one_pos
        (uniformProduct F L p ψ (inverseFrobenius F L) k hkp lam a ha hstable) c : ℂ) := by
  exact centralWeight_uniform F L p ψ (inverseFrobenius F L) k hkp lam a ha hstable
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L) (unitary_power_conditions F) c

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hstable : Stable (scalarFrobenius F L) k lam)

def linearXi : Irr ((Matrix (Index (UniformStaircaseLengthsR2.lengths k 1))
    (Index (UniformStaircaseLengthsR2.lengths k 1)) F)ˣ) :=
  linearCharacter h hb hJordan hGL F L (UniformStaircaseLengthsR2.lengths k 1)
    (rank k 1) (rank_pos Nat.one_pos) (one_size k)
    (linearDualLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)

variable [Algebra (ZMod p) F] (x : Fˣ) (hx : x ^ k = 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index (UniformStaircaseLengthsR2.lengths k 1)) F))
  (hχ : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceLinearStaircaseIsotypicR3.upper F (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearXi F L p ψ k hkp lam h hb hJordan hGL hstable))

include hAbove in
theorem linear_beta_uniform :
    SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
      (CenteredLinearScalarElementR5.lowerElement F (UniformStaircaseLengthsR2.lengths k 1) 0 p x
        (by simpa [UniformStaircaseLengthsR2.lengths] using hx)) =
      SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ 1 *
        (linearPairing F L p ψ 1 Nat.one_pos
          (uniformProduct F L p ψ (scalarFrobenius F L) k hkp lam 1 Nat.one_pos hstable)
          (linearUnitsEquiv F L x) : ℂ) := by
  rw [linear_beta_value h hb hJordan hGL F L (UniformStaircaseLengthsR2.lengths k 1)
    (rank k 1) (rank_pos Nat.one_pos) (one_size k)
    (linearDualLabel F L p ψ k hkp lam 1 Nat.one_pos hstable) 0 x p _ χ hχ hAbove]
  rw [linear_uniformWeight]

end Linear

section Unitary
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
  (e : K →ₐ[F] L) (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hstable : Stable (inverseFrobenius F L) k lam)

def unitaryXi : Irr (unitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)) :=
  unitaryCharacter F K hquad (UniformStaircaseLengthsR2.lengths k 1) (rank k 1) (one_size k)
    h hb hJordan hGU L e (rank_pos Nat.one_pos)
    (unitaryDualLabel F L p ψ k hkp lam 1 Nat.one_pos hstable)

local instance : Finite (specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable [Algebra (ZMod p) F] (x : normOneUnits F K hquad) (hx : x ^ k = 1)
  (χ : Irr (specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (UniformStaircaseLengthsR2.lengths k 1)) χ
    (unitaryXi F L p ψ k hkp lam h hb hJordan K hquad e hGU hstable))

include hAbove in
theorem unitary_beta_uniform :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (UniformStaircaseLengthsR2.lengths k 1)
        0 (one_positive k) x (by simpa [UniformStaircaseLengthsR2.lengths] using hx) p) =
      SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ 1 *
        (unitaryPairing F L p ψ 1 Nat.one_pos
          (uniformProduct F L p ψ (inverseFrobenius F L) k hkp lam 1 Nat.one_pos hstable)
          (unitaryUnitsEquiv F L K hquad e x) : ℂ) := by
  rw [unitary_beta_value F K hquad (UniformStaircaseLengthsR2.lengths k 1) (rank k 1) (one_size k)
    0 (one_positive k) x _ h hb hJordan hGU L e (rank_pos Nat.one_pos)
    (unitaryDualLabel F L p ψ k hkp lam 1 Nat.one_pos hstable) p χ hχ hAbove]
  rw [unitary_uniformWeight]

end Unitary
end Feit.SourceUniformBetaCentralR6
