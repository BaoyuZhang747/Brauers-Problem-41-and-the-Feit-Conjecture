import Feit.SourceUniformSelectedExistenceR6
import Feit.OrdinaryKernelPacketFieldR6

/-! Every original uniform SL/SU restriction constituent has the same field
as the actual constituent constructed from the fixed centered pair. Thus
the original total eta/rho multiplicity-one hypothesis yields the upper
field bound and the compositum equality for every actual constituent,
without any supplied selected constituent or eta-selection condition on it.
The total multiplicity-one assertion remains an OPEN manuscript obligation,
not a new literature input. Original lambda, same psi and exact GU embedding
are retained. No conjugate-pair beta or matched-pair conclusion is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformAllConstituentFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open SourceScalarCyclotomicExponentR6 OrdinarySelectedCyclotomicR6
open OrdinaryUniformSelectorCoordinatesR6 SourceUniformCyclotomicPacketR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

open StandardUnitaryDeterminantQuotientR3

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (Matrix.SpecialLinearGroup.toGL) ∘ (linearUpper F k a).subtype) = 1)


variable (theta : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) theta (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))

include hsep hk hlam htotal hSL hAbove in
theorem linear_constituent_field_join :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi0, hselect, hi, _, hjoin, _, _⟩ :=
    SourceUniformSelectedExistenceR6.linear_exists_selected_fields
      h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam htotal
  have h0 : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi0 (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have he : theta.field = chi0.field :=
    OrdinaryKernelPacketFieldR6.constituent_fields_eq
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
      Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a)))
      (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) chi0 theta h0 hAbove
  rw [he]
  exact hjoin

include hsep hk hlam htotal hSL hAbove in
theorem linear_constituent_field_upper :
    theta.field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  calc
    theta.field ≤ theta.field ⊔ cyclotomicField p := le_sup_left
    _ = _ := linear_constituent_field_join
      h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam htotal theta hAbove
end Linear
section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (toGU F K hquad (rank k a)) ∘ (unitaryUpper F K hquad k a).subtype) = 1)


variable (theta : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) theta (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))

include hsep hk hlam htotal hSU hAbove in
theorem unitary_constituent_field_join :
    theta.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi0, hselect, hi, _, hjoin, _, _⟩ :=
    SourceUniformSelectedExistenceR6.unitary_exists_selected_fields
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
      hSU t hlam htotal
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a)) chi0 (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have he : theta.field = chi0.field :=
    OrdinaryKernelPacketFieldR6.constituent_fields_eq
      (determinantHom F K hquad (rank k a)) (toGU F K hquad (rank k a))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a))
      (determinantHom_ker F K hquad (rank k a))
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) chi0 theta h0 hAbove
  rw [he]
  exact hjoin

include hsep hk hlam htotal hSU hAbove in
theorem unitary_constituent_field_upper :
    theta.field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  calc
    theta.field ≤ theta.field ⊔ cyclotomicField p := le_sup_left
    _ = _ := unitary_constituent_field_join
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
      hSU t hlam htotal theta hAbove
end Unitary

end Feit.SourceUniformAllConstituentFieldsR6
