import Feit.SourceUniformBetaCentralR6
import Feit.SourceUniformScalarValueR6

/-! The actual selected a=1 beta value with the explicit source normalization
of psi(lambda). The signed scalar exponent is derived from the literal
uniform-coset pairing, with the same original chi, canonical Xi, and unitary
embedding e. The eta-selection and LiesAbove hypotheses remain visible. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUniformBetaNormalizedR6
open SourceUniformBetaCentralR6 SourceUniformScalarValueR6
open SourceUniformEigenvalueProductR6 ScalarRootJoinCongruenceR3
open OrdinaryUniformRootCosetR6 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3
open CenteredUnitaryScalarCentralizerR3 DeterminantScalarTorusR5 FullGreenCharacterFormulaInputR4

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (N : ℕ) [NeZero N] (b : ℤ) (hpar : Even N ∨ Odd k)

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hQN : (Nat.card F : ℤ) - 1 = (N : ℤ))
  (hnormalized : (ψ lam).val = chosenRoot k N 1 b)
  (x : Fˣ) (hx : x ^ k = 1)
  (χ : Irr (Matrix.SpecialLinearGroup (Index (UniformStaircaseLengthsR2.lengths k 1)) F))
  (hχ : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceLinearStaircaseIsotypicR3.upper F (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ
    (linearXi F L p ψ k hkp lam h hb hJordan hGL hstable))

include hAbove hQN hnormalized hpar in
theorem linear_beta_normalized :
    SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
      (CenteredLinearScalarElementR5.lowerElement F (UniformStaircaseLengthsR2.lengths k 1) 0 p x
        (by simpa [UniformStaircaseLengthsR2.lengths] using hx)) =
      SourceLinearStaircaseIsotypicR3.beta F (UniformStaircaseLengthsR2.lengths k 1) p χ hχ 1 *
        (((ψ (linearUnitsEquiv F L x).val).val : ℂ) ^ sourceExponent N k 1 b) := by
  rw [linear_beta_uniform F L p ψ k hkp lam h hb hJordan hGL hstable x hx χ hχ hAbove]
  congr 1
  have hv := normalized_pairing_one F L p ψ k hkp (scalarFrobenius F L) lam hstable
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    N 1 b (by simpa only [one_mul] using hQN) hpar hnormalized (linearUnitsEquiv F L x)
  simp only [one_mul] at hv
  exact_mod_cast hv

end Linear

section Unitary
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2)
  (e : K →ₐ[F] L) (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hQN : -(Nat.card F : ℤ) - 1 = -(N : ℤ))
  (hnormalized : (ψ lam).val = chosenRoot k N (-1) b)
  (x : normOneUnits F K hquad) (hx : x ^ k = 1)

local instance : Finite (specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (χ : Irr (specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths k 1)))
  (hχ : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (UniformStaircaseLengthsR2.lengths k 1) → ℂ)
    ((χ : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad
      (UniformStaircaseLengthsR2.lengths k 1)).subtype) = 1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (UniformStaircaseLengthsR2.lengths k 1)) χ
    (unitaryXi F L p ψ k hkp lam h hb hJordan K hquad e hGU hstable))

include hAbove hQN hnormalized hpar in
theorem unitary_beta_normalized :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (UniformStaircaseLengthsR2.lengths k 1)
        0 (one_positive k) x (by simpa [UniformStaircaseLengthsR2.lengths] using hx) p) =
      SourceUnitaryStaircaseIsotypicR3.beta F K hquad (UniformStaircaseLengthsR2.lengths k 1) p χ hχ 1 *
        (((ψ (unitaryUnitsEquiv F L K hquad e x).val).val : ℂ) ^ (-sourceExponent N k (-1) b)) := by
  rw [unitary_beta_uniform F L p ψ k hkp lam h hb hJordan K hquad e hGU hstable x hx χ hχ hAbove]
  congr 1
  have hv := normalized_pairing_one F L p ψ k hkp (inverseFrobenius F L) lam hstable
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    N (-1) b (by simpa only [neg_one_mul] using hQN) hpar hnormalized (unitaryUnitsEquiv F L K hquad e x)
  simp only [neg_one_mul] at hv
  exact_mod_cast hv

end Unitary
end Feit.SourceUniformBetaNormalizedR6
