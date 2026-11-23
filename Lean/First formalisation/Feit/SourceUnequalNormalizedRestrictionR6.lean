import Feit.SourceUnequalNormalizationR6
import Feit.OrdinaryCyclicPacketRestrictionR6
import Feit.SourceUniformScalarArithmeticR6
import Feit.SourcePacketCriterionR6
import Feit.FiniteSourceTwoColourTranslateR6
import Feit.SourcePacketTwoColourR6

/-! The actual normalized source character differs by a constructed
determinant character and has literally the same restricted character function.
Both the scalar normalization and the twist are derived, not supplied. -/

noncomputable section
namespace Feit.SourceUnequalNormalizedRestrictionR6
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3
open SourceScalarNormalizationR6 SourceUniformScalarArithmeticR6
open SourcePacketCriterionR6 FiniteSourceTwoColourTranslateR6
open SourcePacketTwoColourR6 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open NilpotentJordanBasisInputR3 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDeterminantBridgeR5 FiniteFrobeniusPowerTransformR3 ActualSourceScalarLabelsR5
open ScalarRootJoinCongruenceR3 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbsize : 0 < b) (hab : a ≠ b) (hstable : Stable (scalarFrobenius F L) k lam)
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

local instance : NeZero (Nat.card F - 1) := ⟨(linear_modulus_pos F).ne'⟩

include hsep hab hlam in
theorem linear_exists_normalized_twist_restriction :
    ∃ (lam0 : Lˣ) (hs : Stable (scalarFrobenius F L) k lam0) (ell : Fˣ →* ℂˣ),
      (ψ lam0).val = chosenRoot k (Nat.card F - 1) 1 t ∧
      linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbsize) p ψ
        (linearScalarLabel F L p ψ k h2kp lam0 a b ha hbsize hs) =
        (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbsize) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hbsize hstable)).twist (ell.comp Matrix.GeneralLinearGroup.det) ∧
      (fun x : Matrix.SpecialLinearGroup (Fin (rank k a b)) F =>
        (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbsize) p ψ
        (linearScalarLabel F L p ψ k h2kp lam0 a b ha hbsize hs)) (Matrix.SpecialLinearGroup.toGL x)) =
      (fun x : Matrix.SpecialLinearGroup (Fin (rank k a b)) F =>
        (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbsize) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hbsize hstable)) (Matrix.SpecialLinearGroup.toGL x)) := by
  let : NeZero (rank k a b) := ⟨(Nat.ne_of_gt (rank_pos ha hbsize))⟩
  obtain ⟨lam0, hs, hnorm, hpacket⟩ :=
    SourceUnequalNormalizationR6.linear_exists_normalized_packet h hb hJordan hGL hsep F L p ψ k h2kp lam a b ha hbsize hab hstable t hlam
  obtain ⟨ell, htwist, hrestr⟩ :=
    OrdinaryCyclicPacketRestrictionR6.exists_twist_restriction_eq
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a b))) Matrix.GeneralLinearGroup.det_surjective _ _ hpacket
  exact ⟨lam0, hs, ell, hnorm, htwist, hrestr⟩
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbsize : 0 < b) (hab : a ≠ b) (hstable : Stable (inverseFrobenius F L) k lam)
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

local instance : NeZero (Nat.card F + 1) := ⟨(unitary_modulus_pos F).ne'⟩
local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : IsCyclic (normOneUnits F K hquad) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsep hab hlam in
theorem unitary_exists_normalized_twist_restriction :
    ∃ (lam0 : Lˣ) (hs : Stable (inverseFrobenius F L) k lam0) (ell : normOneUnits F K hquad →* ℂˣ),
      (ψ lam0).val = chosenRoot k (Nat.card F + 1) (-1) t ∧
      unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbsize) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam0 a b ha hbsize hs) =
        (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbsize) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hbsize hstable)).twist (ell.comp (determinantHom F K hquad (rank k a b))) ∧
      (fun x : standardSU F K hquad (rank k a b) =>
        (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbsize) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam0 a b ha hbsize hs)) ((toGU F K hquad (rank k a b)) x)) =
      (fun x : standardSU F K hquad (rank k a b) =>
        (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbsize) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hbsize hstable)) ((toGU F K hquad (rank k a b)) x)) := by
  
  obtain ⟨lam0, hs, hnorm, hpacket⟩ :=
    SourceUnequalNormalizationR6.unitary_exists_normalized_packet h hb hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hbsize hab hstable t hlam
  obtain ⟨ell, htwist, hrestr⟩ :=
    OrdinaryCyclicPacketRestrictionR6.exists_twist_restriction_eq
      (determinantHom F K hquad (rank k a b)) (toGU F K hquad (rank k a b)) (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b)) (determinantHom_ker F K hquad (rank k a b)) (determinantHom_surjective F K hquad (rank k a b) (rank_pos ha hbsize)) _ _ hpacket
  exact ⟨lam0, hs, ell, hnorm, htwist, hrestr⟩
end Unitary

end Feit.SourceUnequalNormalizedRestrictionR6
