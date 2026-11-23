import Feit.SourceUniformSelectedFieldsR6
import Feit.SourceUniformConstituentFieldsR6

/-! The actual selected uniform constituent has the prescribed field after
adjoining the p-th roots of unity. The lower bound applies to every actual
restriction constituent; the upper bound uses the literal total eta
restriction multiplicity being one. That total multiplicity remains an OPEN
manuscript obligation, not a published input or a field-equality premise.
Original lambda, same psi and the explicit GU embedding are retained.
No individual field equality, beta transport or full Proposition 6.2 is claimed. -/

noncomputable section
namespace Feit.SourceUniformSelectedFieldJoinR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open OrdinaryUniformSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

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
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hselect : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    (chi.realization.representation.character ∘ (linearUpper F k a).subtype) = 1)
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘
      Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) = 1)

include hsep hk hlam hAbove hselect htotal hSL in
theorem linear_chi_field_join :
    chi.field ⊔ cyclotomicField p =
      cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  apply le_antisymm
  · exact sup_le (SourceUniformSelectedFieldsR6.linear_chi_field_le
      h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam chi hAbove hselect htotal) le_sup_right
  · exact sup_le
      ((SourceUniformConstituentFieldsR6.linear_constituent_field_lower
        h hb hJordan hGL hsep F L p ψ k hkp lam a ha hstable
        hSL t hlam chi hAbove).trans le_sup_left) le_sup_right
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
  (t : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (chi : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hselect : characterInnerProduct
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    (chi.realization.representation.character ∘ (unitaryUpper F K hquad k a).subtype) = 1)
  (htotal : characterInnerProduct
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘
      toGU F K hquad (rank k a) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include hsep hk hlam hAbove hselect htotal hSU in
theorem unitary_chi_field_join :
    chi.field ⊔ cyclotomicField p =
      cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  apply le_antisymm
  · exact sup_le (SourceUniformSelectedFieldsR6.unitary_chi_field_le
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
      hSU t hlam chi hAbove hselect htotal) le_sup_right
  · exact sup_le
      ((SourceUniformConstituentFieldsR6.unitary_constituent_field_lower
        h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam a ha hstable
        t hlam hSU chi hAbove).trans le_sup_left) le_sup_right
end Unitary

end Feit.SourceUniformSelectedFieldJoinR6
