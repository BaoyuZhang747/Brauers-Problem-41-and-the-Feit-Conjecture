import Feit.SourceUnequalSelectedFieldsR6
import Feit.OrdinarySelectedExistenceR6

/-! The fixed actual unequal centered pair and literal total eta/rho
multiplicity one construct a selected canonical-packet constituent and its
actual beta, with individual upper bound and compositum equality. The lengths
are k*((a-i)+(b-i)), a>b>=1, and k=1 is retained. No chosen constituent or eta
selection is supplied. The total multiplicity-one assertion remains an OPEN
manuscript obligation; no pair-selection bijection or matched pair is claimed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalSelectedExistenceR6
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


include hsep hlam htotal hSL in
theorem linear_exists_selected_fields :
    ∃ (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
      (hselect : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
        ((chi : _ → ℂ) ∘ (linearUpper F k a b hab).subtype) = 1),
      characterInnerProduct (chi : _ → ℂ) ((linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (Matrix.SpecialLinearGroup.toGL)) = 1 ∧
      (∀ psi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
        Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) psi (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) →
        Irr.LiesAbove (linearUpper F k a b hab).subtype (linearEta F k a b hab p) psi → psi = chi) ∧
      chi.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p ∧
      cyclotomicField p ≤ (linearBeta F k a b hab p chi hselect).field ∧
      (linearBeta F k a b hab p chi hselect).field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi, hi, hj⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    (Matrix.SpecialLinearGroup.toGL) (linearUpper F k a b hab).subtype (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (linearEta F k a b hab p) htotal
  have hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have heta : Irr.LiesAbove (linearUpper F k a b hab).subtype (linearEta F k a b hab p) chi := by
    change _ ≠ 0
    rw [hj]
    exact one_ne_zero
  have hreal := linear_realization_multiplicity F k a b hab p chi hj
  refine ⟨chi, hj, hi, ?_, ?_, ?_, ?_⟩
  · intro psi hp hq
    exact OrdinarySelectedPacketR6.selected_unique (Matrix.SpecialLinearGroup.toGL) (linearUpper F k a b hab).subtype
      (linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
      (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (linearEta F k a b hab p) htotal chi psi hAbove heta hp hq
  · exact SourceUnequalSelectedFieldsR6.linear_chi_field_join
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam chi hAbove hreal htotal
  · exact (linear_beta_field_bounds F k a b hab p chi hj (NeZero.pos k) hb).1
  · exact SourceUnequalSelectedFieldsR6.linear_beta_field_le
      h hbasis hJordan hGL hsep F L p ψ k h2kp lam a b ha hb hab hstable
      hSL t hlam chi hAbove hreal htotal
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


include hsep hlam htotal hSU in
theorem unitary_exists_selected_fields :
    ∃ (chi : Irr (standardSU F K hquad (rank k a b)))
      (hselect : characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
        ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1),
      characterInnerProduct (chi : _ → ℂ) ((unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ∘ (toGU F K hquad (rank k a b))) = 1 ∧
      (∀ psi : Irr (standardSU F K hquad (rank k a b)),
        Irr.LiesAbove (toGU F K hquad (rank k a b)) psi (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) →
        Irr.LiesAbove (unitaryUpper F K hquad k a b hab).subtype (unitaryEta F K hquad k a b hab p) psi → psi = chi) ∧
      chi.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p ∧
      cyclotomicField p ≤ (unitaryBeta F K hquad k a b hab p chi hselect).field ∧
      (unitaryBeta F K hquad k a b hab p chi hselect).field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi, hi, hj⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    (toGU F K hquad (rank k a b)) (unitaryUpper F K hquad k a b hab).subtype (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (unitaryEta F K hquad k a b hab p) htotal
  have hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have heta : Irr.LiesAbove (unitaryUpper F K hquad k a b hab).subtype (unitaryEta F K hquad k a b hab p) chi := by
    change _ ≠ 0
    rw [hj]
    exact one_ne_zero
  have hreal := unitary_realization_multiplicity F K hquad k a b hab p chi hj
  refine ⟨chi, hj, hi, ?_, ?_, ?_, ?_⟩
  · intro psi hp hq
    exact OrdinarySelectedPacketR6.selected_unique (toGU F K hquad (rank k a b)) (unitaryUpper F K hquad k a b hab).subtype
      (unitaryRho h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
      (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) (unitaryEta F K hquad k a b hab p) htotal chi psi hAbove heta hp hq
  · exact SourceUnequalSelectedFieldsR6.unitary_chi_field_join
      h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      hSU t hlam chi hAbove hreal htotal
  · exact (unitary_beta_field_bounds F K hquad k a b hab p chi hj (NeZero.pos k) hb).1
  · exact SourceUnequalSelectedFieldsR6.unitary_beta_field_le
      h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb hab hstable
      hSU t hlam chi hAbove hreal htotal
end Unitary

end Feit.SourceUnequalSelectedExistenceR6
