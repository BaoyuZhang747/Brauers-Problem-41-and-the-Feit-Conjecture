import Feit.SourceOptionalWordActionR8

/-! A fixed ORIGINAL SL constituent under a WHOLE optional graph-field word
gives multiplicity invariance for the specified extension, in particular
the literal prime Frobenius power. The scalar belongs to the original
degree-one torus; no field or graph factor is separately fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearWholeWordWeightsR8
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 SourceOptionalWordActionR8
open SourceFullGreenDomainR6 SourceScalarDomainLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

open NormalizedLinearSourceCharacterInterfaceR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

local notation "alphaW" => ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha

include hE2 hrho hchi hsep hGL in
theorem points (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool)
    (tau : F≃+*F) (sigma : L≃+*L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*linear F n b tau) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,
      pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨ell,he⟩ := twist_of_conjugate_fixed GeneralLinearGroup.det SpecialLinearGroup.toGL
    SpecialLinearGroup.toGL_injective (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin n))
    GeneralLinearGroup.det_surjective rho chi hchi g (LinearMatrixConjugationR3.specialLinear g)
    (LinearMatrixConjugationR3.toGL_specialLinear g) (linear F n b tau)
    (StandardUnitaryMatrixActionsR7.matrixAction F tau b) (linear_toGL F n b tau) hfix
  have hcan := SourceLinearCharacterIdentificationR6.original_eq_canonical
    h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho
  rw [GreenAllRankCharactersR6.linearFull_pos h hb hJordan hGL F L n hn] at hcan
  rw [hcan] at he
  have hp : ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,
      pointLabel L (scalarFrobenius F L) (commonLevel n) n alphaW
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      pointLabel L (scalarFrobenius F L) (commonLevel n) n alphaW x := by
    cases b with
    | false =>
      change Irr.automorphism (MatrixGraphFrobeniusR3.coefficients tau)
        (linearRho h hb hJordan hGL F L n hn p psi alphaW)=_ at he
      rw [← linearRho_coefficients F L p psi h hb hJordan hGL n hn tau sigma hs] at he
      obtain ⟨c,hc⟩ := SourceLinearCharacterWeightReturnR6.scalar_of_twist
        h hb hJordan hGL hsep F L p psi n hn alphaW _ ell he
      refine ⟨FiniteTorusDomainActionR6.torusEquiv (scalarFrobenius F L)
        (Units.mapEquiv sigma.toMulEquiv) (MatrixPrimaryDomainR6.units_commute_frobenius F L sigma) 1 c,?_⟩
      exact SourceScalarDomainWeightReturnR6.corrected_points L (scalarFrobenius F L)
        (Units.mapEquiv sigma.toMulEquiv) (MatrixPrimaryDomainR6.units_commute_frobenius F L sigma)
        (commonLevel n) n F p psi (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
        (commonLevel_pos n) alphaW c hc
    | true =>
      exact SourceGraphFieldCharacterReturnR6.linear_points
        h hb hJordan hGL hsep F L p psi n hn alphaW tau sigma hs ell he
  obtain ⟨c,hc⟩ := hp
  refine ⟨c,fun x => ?_⟩
  have he := congrArg YoungDiagram.transpose (hc x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose,YoungDiagram.transpose_transpose] using he

include hE2 hrho hchi hsep hGL in
theorem weight (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool)
    (tau : F≃+*F) (sigma : L≃+*L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*linear F n b tau) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,
      ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨c,hc⟩ := points h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g b tau sigma hs hfix
  exact ⟨c,fun x => congrArg YoungDiagram.card (hc x)⟩

include hE2 hrho hchi hsep hGL in
theorem prime_weight [Algebra (ZMod p) F] (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
      linear F n b (linearPrimeRing F p k)) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,
      ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x :=
  weight h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g b
    (linearPrimeRing F p k) (iterateFrobeniusEquiv L p k) (linearPrimeRing_extension F L p k) hfix

end Feit.SourceLinearWholeWordWeightsR8
