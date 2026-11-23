import Feit.SourceUnequalSelectedExistenceR6
import Feit.OrdinaryKernelPacketFieldR6

/-! Every actual original unequal-staircase SL/SU constituent has the
same field as the constituent selected by the fixed actual centered pair.
The literal total eta/rho multiplicity-one assumption constructs that selected
constituent internally; actual determinant-kernel Clifford conjugacy transfers
its upper field bound and compositum equality to the arbitrary original theta.
No selected constituent or eta selection for theta is supplied. Total1 remains
OPEN. Original lambda, same psi, GU embedding and k=1 are retained. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalAllConstituentFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open SourceScalarCyclotomicExponentR6 OrdinarySelectedCyclotomicR6
open OrdinaryUnequalSelectorCoordinatesR6 SourcePacketCyclotomicEquationR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

open StandardUnitaryDeterminantQuotientR3

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (Matrix.SpecialLinearGroup.toGL) ∘ (linearUpper F k a b hab).subtype) = 1)


variable (theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) theta (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))

include hsep hlam htotal hSL hAbove in
theorem linear_constituent_field_join :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi0, hselect, hi, _, hjoin, _, _⟩ :=
    SourceUnequalSelectedExistenceR6.linear_exists_selected_fields
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam htotal
  have h0 : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi0 (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have he : theta.field = chi0.field :=
    OrdinaryKernelPacketFieldR6.constituent_fields_eq
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
      Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a b)))
      (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) chi0 theta h0 hAbove
  rw [he]
  exact hjoin

include hsep hlam htotal hSL hAbove in
theorem linear_constituent_field_upper :
    theta.field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  calc
    theta.field ≤ theta.field ⊔ cyclotomicField p := le_sup_left
    _ = _ := linear_constituent_field_join
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam htotal theta hAbove
end Linear
section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (toGU F K hquad (rank k a b)) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)


variable (theta : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)))

include hsep hlam htotal hSU hAbove in
theorem unitary_constituent_field_join :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi0, hselect, hi, _, hjoin, _, _⟩ :=
    SourceUnequalSelectedExistenceR6.unitary_exists_selected_fields
      h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      hSU t hlam htotal
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi0 (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have he : theta.field = chi0.field :=
    OrdinaryKernelPacketFieldR6.constituent_fields_eq
      (determinantHom F K hquad (rank k a b)) (toGU F K hquad (rank k a b))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
      (determinantHom_ker F K hquad (rank k a b))
      (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) chi0 theta h0 hAbove
  rw [he]
  exact hjoin

include hsep hlam htotal hSU hAbove in
theorem unitary_constituent_field_upper :
    theta.field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  calc
    theta.field ≤ theta.field ⊔ cyclotomicField p := le_sup_left
    _ = _ := unitary_constituent_field_join
      h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      hSU t hlam htotal theta hAbove
end Unitary

end Feit.SourceUnequalAllConstituentFieldsR6
