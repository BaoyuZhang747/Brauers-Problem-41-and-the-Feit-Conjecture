import Feit.SourceOptionalWordActionR8

/-! Whole optional graph-field fixedness of the ORIGINAL SU constituent
forces the actual same-psi partition and multiplicity return for a specified
extension, hence the literal prime power. SAME e and original U/E2 retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWholeWordWeightsR8
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 SourceOptionalWordActionR8
open SourceFullGreenDomainR6 SourceScalarDomainLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

open NormalizedUnitarySourceCharacterInterfaceR6
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

local notation "alphaW" => ScalarLabelTransposeR6.transpose L (inverseFrobenius F L) (commonLevel n) n alpha

include hE2 hrho hchi hsep hGU in
theorem points (g : standardGU F K hquad n) (b : Bool) (tau : K≃+*K) (sigma : L≃+*L)
    (hs : ∀x,sigma (e x)=e (tau x))
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      unitary F K hquad n b tau) chi=chi) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,
      pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨ell,he⟩ := twist_of_conjugate_fixed
    (determinantHom F K hquad n) (toGU F K hquad n)
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n)
    (determinantHom_ker F K hquad n) (determinantHom_surjective F K hquad n hn)
    rho chi hchi g (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g)
    (fun _ => Subtype.ext rfl) (unitary F K hquad n b tau)
    (StandardUnitaryMatrixActionsR7.groupAction F n K hquad tau b) (unitary_toGU F K hquad n b tau) hfix
  have hcan : rho=unitaryRho h hb hJordan hGU F K L hquad e n hn p psi alphaW := by
    rw [hrho]
    unfold unitaryRho
    rw [SourceScalarTransposeDualityR6.unitary_dual_transpose]
    exact character_eq_canonical F K L hquad e p psi h hb hJordan hGU
      (actualUnitaryTorusCoordinates F K L hquad e hGrove) U hE2 n hn alpha
  rw [hcan] at he
  have hp : ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,
      pointLabel L (inverseFrobenius F L) (commonLevel n) n alphaW
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      pointLabel L (inverseFrobenius F L) (commonLevel n) n alphaW x := by
    cases b with
    | false =>
      exact SourceUnitaryCharacterWeightReturnR6.coefficients_points
        h hb hJordan hGU hsep F K L hquad e p psi n hn alphaW tau sigma hs ell he
    | true =>
      exact SourceGraphFieldCharacterReturnR6.unitary_points
        h hb hJordan hGU hsep F K L hquad e p psi n hn alphaW tau sigma hs ell he
  obtain ⟨c,hc⟩ := hp
  refine ⟨c,fun x => ?_⟩
  have he := congrArg YoungDiagram.transpose (hc x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose,YoungDiagram.transpose_transpose] using he

include hE2 hrho hchi hsep hGU in
theorem weight (g : standardGU F K hquad n) (b : Bool) (tau : K≃+*K) (sigma : L≃+*L)
    (hs : ∀x,sigma (e x)=e (tau x))
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      unitary F K hquad n b tau) chi=chi) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,
      ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨c,hc⟩ := points h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2
    n hn alpha rho hrho chi hchi g b tau sigma hs hfix
  exact ⟨c,fun x => congrArg YoungDiagram.card (hc x)⟩

include hE2 hrho hchi hsep hGU in
theorem prime_weight [Algebra (ZMod p) K] (g : standardGU F K hquad n) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      unitary F K hquad n b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)) chi=chi) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,
      ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x :=
  weight h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi
    g b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (iterateFrobeniusEquiv L p k)
      (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k) hfix

end Feit.SourceUnitaryWholeWordWeightsR8
