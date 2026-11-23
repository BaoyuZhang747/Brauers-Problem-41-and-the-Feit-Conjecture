import Feit.SourceLinearDegreeOneReturnR7
import Feit.SourceLinearCharacterIdentificationR6
import Feit.OrdinaryLiftFixedConstituentR6
import Feit.StandardLinearAutomorphismsR3

/-! A fixed ORIGINAL SL constituent under an actual matrix field/graph
automorphism, allowing actual GL conjugation, forces a corrected action
preserving the original published scalar multiplicities. Clifford theory
derives the determinant twist; genuine same-psi covariance and injectivity
derive the label return. The source transpose is removed by its literal involution; actual
degree-one corrections and full original partition equality are retained. No ambient-character fixedness, action-comparison,
weighted-invariance or manuscript conclusion is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearConstituentDegreeOneR7
open FiniteTorusCharacterFourierR3 ScalarLabelPointExtensionR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6

private theorem twist_of_fixed_conjugate
    (F : Type) [Field F] [Finite F] (n : ℕ) (hn : 0<n)
    (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ)
    (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
    (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (b : MulAut (SpecialLinearGroup (Fin n) F))
    (E : MulAut (Matrix (Fin n) (Fin n) F)ˣ)
    (hE : ∀x,E (SpecialLinearGroup.toGL x)=SpecialLinearGroup.toGL (b x))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*b) chi=chi) :
    ∃ ell : Fˣ →* ℂˣ, Irr.automorphism E rho=rho.twist (ell.comp GeneralLinearGroup.det) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hs : ∀x,(MulAut.conj g*E) (SpecialLinearGroup.toGL x)=
      SpecialLinearGroup.toGL ((LinearMatrixConjugationR3.specialLinear g*b) x) := by
    intro x
    change g*E (SpecialLinearGroup.toGL x)*g⁻¹=
      SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear g (b x))
    rw [hE,LinearMatrixConjugationR3.toGL_specialLinear]
  obtain ⟨ell,he,_⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    GeneralLinearGroup.det SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin n))
    GeneralLinearGroup.det_surjective rho chi hchi
    (LinearMatrixConjugationR3.specialLinear g*b) (MulAut.conj g*E) hs hfix
  have hi (theta : Irr (Matrix (Fin n) (Fin n) F)ˣ) :
      Irr.automorphism (MulAut.conj g) theta=theta := by
    apply Irr.ext
    intro x
    rw [Irr.automorphism_apply]
    change theta (g⁻¹*x*g)=theta x
    simpa only [inv_inv] using theta.apply_conj x g⁻¹
  rw [Irr.automorphism_mul,hi] at he
  exact ⟨ell,he⟩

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
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

local notation "alphaW" => ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha

include hE2 hrho in
private theorem canonical_original : rho=linearRho h hb hJordan hGL F L n hn p psi alphaW := by
  have he := SourceLinearCharacterIdentificationR6.original_eq_canonical
    h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho
  rw [GreenAllRankCharactersR6.linearFull_pos h hb hJordan hGL F L n hn] at he
  exact he

include hE2 hrho hchi hsep hGL in
theorem coefficients_points (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau)
      chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
      ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=
        pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨ell,he⟩ := twist_of_fixed_conjugate F n hn rho chi hchi g
    (LinearCoefficientAutomorphismsR3.specialLinear tau)
    (MatrixGraphFrobeniusR3.coefficients tau) (fun _ => Units.ext rfl) hfix
  rw [canonical_original h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho] at he
  obtain ⟨sigma,hs⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension F L (algebraMap F L) tau
  obtain ⟨c,hc⟩ := SourceLinearDegreeOneReturnR7.coefficients_points
    h hb hJordan hGL hsep F L p psi n hn alphaW tau sigma hs ell he
  refine ⟨sigma,hs,c,?_⟩
  intro x
  have hp := congrArg YoungDiagram.transpose (hc x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose, YoungDiagram.transpose_transpose] using hp

include hE2 hrho hchi hsep hGL in
theorem coefficients_weight (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau)
      chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
      ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=
        weight L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨sigma,hs,c,hc⟩ := coefficients_points h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,c,fun x => congrArg YoungDiagram.card (hc x)⟩

include hE2 hrho hchi hsep hGL in
theorem graph_points (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n))
      chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
      pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨ell,he⟩ := twist_of_fixed_conjugate F n hn rho chi hchi g
    (StandardLinearAutomorphismsR3.graph F (Fin n)) MatrixGraphFrobeniusR3.inverseTranspose
    (fun x => (StandardLinearAutomorphismsR3.toGL_graph F (Fin n) x).symm) hfix
  rw [canonical_original h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho] at he
  obtain ⟨z,hz⟩ := SourceLinearDegreeOneReturnR7.graph_points
    h hb hJordan hGL hsep F L p psi n hn alphaW ell he
  refine ⟨z,?_⟩
  intro x
  have hp := congrArg YoungDiagram.transpose (hz x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose, YoungDiagram.transpose_transpose] using hp

include hE2 hrho hchi hsep hGL in
theorem graph_weight (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n))
      chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
      weight L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨c,hc⟩ := graph_points h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g hfix
  exact ⟨c,fun x => congrArg YoungDiagram.card (hc x)⟩

end Feit.SourceLinearConstituentDegreeOneR7
