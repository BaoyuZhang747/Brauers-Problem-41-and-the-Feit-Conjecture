import Feit.SourcePacketCyclotomicFieldsR6
import Feit.OrdinaryKernelPacketFieldR6

/-! The packet fixed-field calculation supplies a cyclotomic lower bound
for every actual unequal-staircase restriction constituent. The exact source
two-colour label, original lambda, same psi, sign and GU embedding are retained.
The inclusion follows from actual Clifford conjugacy and determinant kernels.
Individual-field equality, selected-character upper bounds and beta values
remain separate conclusions. -/

noncomputable section
namespace Feit.SourceUnequalConstituentFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 FiniteSourceTwoColourTorusR6
open OrdinaryUniformRootCosetR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryDeterminantQuotientR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)

include hsep hab hSL hlam in
theorem linear_constituent_field_lower
    (θ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
    (hθ : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL θ
      (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable))) :
    cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ≤ θ.field := by
  rw [← SourcePacketCyclotomicFieldsR6.linear_packet_fixedField
    h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable hSL t hlam]
  exact OrdinaryKernelPacketFieldR6.packetFixedField_le_constituent_field
    Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a b)))
    _ θ hθ hSL
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (t : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))

include hsep hab hSU hlam in
theorem unitary_constituent_field_lower
    (θ : Irr (standardSU F K hquad (rank k a b)))
    (hθ : Irr.LiesAbove (toGU F K hquad (rank k a b)) θ
      (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable))) :
    cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ≤ θ.field := by
  rw [← SourcePacketCyclotomicFieldsR6.unitary_packet_fixedField
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable t hlam hSU]
  exact OrdinaryKernelPacketFieldR6.packetFixedField_le_constituent_field
    (determinantHom F K hquad (rank k a b)) (toGU F K hquad (rank k a b))
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
    (determinantHom_ker F K hquad (rank k a b)) _ θ hθ hSU
end Unitary

end Feit.SourceUnequalConstituentFieldsR6
