import Feit.SourceLinearConstituentWeightsR6
import Feit.StandardLinearGraphPresentArithmeticR7

/-! Original fixed-torus graph scalar for Type A Case 2. The retained determinant
line and scalar-label identification already select c in the degree-one fixed
torus. We retain z=c^-1 in that subgroup instead of forgetting its fixedness.
This does not identify z with a different old Classical.choose witness. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALinearOriginalGraphScalarR44
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 FiniteTorusCharacterFourierR3
open SourceFullGreenDomainR6 SourceScalarDomainLabelsR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0 < n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (GeneralLinearGroup (Fin n) F)) (hrho : rho = U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

include hE2 hrho hchi hsep hGL in
/-- A corrected graph fixing the SAME original constituent produces a literal
fixed-torus scalar; no weight invariance or finite-field membership is input. -/
theorem exists_fixed_scalar (g : GeneralLinearGroup (Fin n) F)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g * StandardLinearAutomorphismsR3.graph F (Fin n))
      chi = chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∀ x, weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val * x⁻¹) =
        weight L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let E : MulAut (GeneralLinearGroup (Fin n) F) := MatrixGraphFrobeniusR3.inverseTranspose
  let b : MulAut (SpecialLinearGroup (Fin n) F) := StandardLinearAutomorphismsR3.graph F (Fin n)
  have hs (x : SpecialLinearGroup (Fin n) F) :
      (MulAut.conj g * E) (SpecialLinearGroup.toGL x) =
        SpecialLinearGroup.toGL ((LinearMatrixConjugationR3.specialLinear g * b) x) := by
    change g * E (SpecialLinearGroup.toGL x) * g⁻¹ =
      SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear g (b x))
    rw [LinearMatrixConjugationR3.toGL_specialLinear]
    rw [StandardLinearAutomorphismsR3.toGL_graph]
  obtain ⟨ell, he, _⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    GeneralLinearGroup.det SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin n))
    GeneralLinearGroup.det_surjective rho chi hchi
    (LinearMatrixConjugationR3.specialLinear g * b) (MulAut.conj g * E) hs hfix
  have hi (theta : Irr (GeneralLinearGroup (Fin n) F)) :
      Irr.automorphism (MulAut.conj g) theta = theta := by
    apply Irr.ext
    intro x
    rw [Irr.automorphism_apply]
    change theta (g⁻¹ * x * g) = theta x
    simpa only [inv_inv] using theta.apply_conj x g⁻¹
  rw [Irr.automorphism_mul, hi] at he
  have hcanonical := SourceLinearCharacterIdentificationR6.original_eq_canonical
    h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho
  rw [GreenAllRankCharactersR6.linearFull_pos h hb hJordan hGL F L n hn] at hcanonical
  rw [hcanonical] at he
  change Irr.automorphism MatrixGraphFrobeniusR3.inverseTranspose _ = _ at he
  rw [← SourceFullGreenDomainR6.linearRho_graph F L p psi h hb hJordan hGL n hn] at he
  obtain ⟨c, hc⟩ := SourceLinearCharacterWeightReturnR6.scalar_of_twist
    h hb hJordan hGL hsep F L p psi n hn
      (ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha) _ ell he
  refine ⟨c⁻¹, ?_⟩
  have hw := SourceScalarDomainWeightReturnR6.corrected_weight L (scalarFrobenius F L)
    (MulEquiv.inv Lˣ) (MatrixPrimaryDomainR6.inverse_commute_frobenius F L)
    (commonLevel n) n F p psi (Nat.card F : ℤ) (ActualSourceScalarLabelsR5.linear_power F L)
    (ActualSourceScalarLabelsR5.linear_cast_zero F L) (commonLevel_pos n)
    (ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha) c hc
  change ∀ x, weight L (scalarFrobenius F L) (commonLevel n) n
    (ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha)
      (c.val⁻¹ * x⁻¹) = weight L (scalarFrobenius F L) (commonLevel n) n
        (ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha) x at hw
  change ∀ x, weight L (scalarFrobenius F L) (commonLevel n) n alpha (c.val⁻¹ * x⁻¹) =
    weight L (scalarFrobenius F L) (commonLevel n) n alpha x
  simpa only [ScalarLabelTransposeR6.weight_transpose] using hw

include hE2 hrho hchi hsep hGL in
/-- Actual graph-present outer stabilizer supplies the correcting matrix, so
only the manuscript's graph-present case hypothesis is retained. -/
theorem exists_from_original_outer
    [Algebra (ZMod p) F]
    (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
    [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
    [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
    (hn3 : 3 ≤ n) (f : ℕ) (hq : Nat.card F = p ^ f)
    (hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n)
      (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈
        StandardLinearStabilizerImageR7.image F (Fin n) chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∀ x, weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val * x⁻¹) =
        weight L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨_, _, _, _, _, _, _, g, hg⟩ :=
    StandardLinearGraphPresentArithmeticR7.pureGraph_arithmetic F (Fin n) p hKL
      (by simpa using hn3) f hq chi hgraphE
  exact exists_fixed_scalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha
    rho hrho chi hchi g hg

end Feit.TypeALinearOriginalGraphScalarR44
