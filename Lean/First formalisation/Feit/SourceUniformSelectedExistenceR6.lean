import Feit.SourceUniformSelectedFieldsR6
import Feit.OrdinarySelectedExistenceR6
import Feit.SourceUniformSelectedFieldJoinR6

/-! For the fixed actual uniform centered pair, the literal total eta
restriction multiplicity-one hypothesis constructs a unique canonical-packet
constituent and the beta selected inside it, with their proved field bounds.
No chosen constituent or selected multiplicity is supplied. The source total
multiplicity-one hypothesis is still OPEN; this does not establish selection
for every original constituent or the full matched-pair proposition. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformSelectedExistenceR6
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


include hsep hk hlam htotal hSL in
theorem linear_exists_selected_fields :
    ∃ (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
      (hselect : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
        ((chi : _ → ℂ) ∘ (linearUpper F k a).subtype) = 1),
      characterInnerProduct (chi : _ → ℂ) ((linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (Matrix.SpecialLinearGroup.toGL)) = 1 ∧
      (∀ psi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F),
        Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) psi (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) →
        Irr.LiesAbove (linearUpper F k a).subtype (linearEta F k a p) psi → psi = chi) ∧
      chi.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p ∧
      cyclotomicField p ≤ (linearBeta F k a p chi hselect).field ∧
      (linearBeta F k a p chi hselect).field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi, hi, hj⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    (Matrix.SpecialLinearGroup.toGL) (linearUpper F k a).subtype (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) (linearEta F k a p) htotal
  have hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have heta : Irr.LiesAbove (linearUpper F k a).subtype (linearEta F k a p) chi := by
    change _ ≠ 0
    rw [hj]
    exact one_ne_zero
  have hreal := linear_realization_multiplicity F k a p chi hj
  refine ⟨chi, hj, hi, ?_, ?_, ?_, ?_⟩
  · intro psi hp hq
    exact OrdinarySelectedPacketR6.selected_unique (Matrix.SpecialLinearGroup.toGL) (linearUpper F k a).subtype
      (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) (linearEta F k a p) htotal chi psi hAbove heta hp hq
  · exact SourceUniformSelectedFieldJoinR6.linear_chi_field_join
      h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam chi hAbove hreal htotal
  · exact (linear_beta_field_bounds F k a p chi hj hk (by omega)).1
  · exact SourceUniformSelectedFieldsR6.linear_beta_field_le
      h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable
      hSL t hlam chi hAbove hreal htotal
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


include hsep hk hlam htotal hSU in
theorem unitary_exists_selected_fields :
    ∃ (chi : Irr (standardSU F K hquad (rank k a)))
      (hselect : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
        ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1),
      characterInnerProduct (chi : _ → ℂ) ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (toGU F K hquad (rank k a))) = 1 ∧
      (∀ psi : Irr (standardSU F K hquad (rank k a)),
        Irr.LiesAbove (toGU F K hquad (rank k a)) psi (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) →
        Irr.LiesAbove (unitaryUpper F K hquad k a).subtype (unitaryEta F K hquad k a p) psi → psi = chi) ∧
      chi.field ⊔ cyclotomicField p = cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p ∧
      cyclotomicField p ≤ (unitaryBeta F K hquad k a p chi hselect).field ∧
      (unitaryBeta F K hquad k a p chi hselect).field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  obtain ⟨chi, hi, hj⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    (toGU F K hquad (rank k a)) (unitaryUpper F K hquad k a).subtype (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) (unitaryEta F K hquad k a p) htotal
  have hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) := by
    change _ ≠ 0
    rw [hi]
    exact one_ne_zero
  have heta : Irr.LiesAbove (unitaryUpper F K hquad k a).subtype (unitaryEta F K hquad k a p) chi := by
    change _ ≠ 0
    rw [hj]
    exact one_ne_zero
  have hreal := unitary_realization_multiplicity F K hquad k a p chi hj
  refine ⟨chi, hj, hi, ?_, ?_, ?_, ?_⟩
  · intro psi hp hq
    exact OrdinarySelectedPacketR6.selected_unique (toGU F K hquad (rank k a)) (unitaryUpper F K hquad k a).subtype
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) (unitaryEta F K hquad k a p) htotal chi psi hAbove heta hp hq
  · exact SourceUniformSelectedFieldJoinR6.unitary_chi_field_join
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
      hSU t hlam chi hAbove hreal htotal
  · exact (unitary_beta_field_bounds F K hquad k a p chi hj hk (by omega)).1
  · exact SourceUniformSelectedFieldsR6.unitary_beta_field_le
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable
      hSU t hlam chi hAbove hreal htotal
end Unitary

end Feit.SourceUniformSelectedExistenceR6
