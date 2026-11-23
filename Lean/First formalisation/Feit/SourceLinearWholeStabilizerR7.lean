import Feit.StandardLinearStabilizerImageR7
import Feit.SourceLinearConstituentDegreeOneR7
import Feit.SourceGraphFieldConstituentWeightsR6

/-! Every element of the WHOLE original SL character stabilizer, and every
element of its actual inner-diagonal quotient image, has a literal field or
combined graph-field representative preserving the SAME original full point
labels after a derived degree-one scalar correction. No separately fixed
field/graph factors, chosen case, or scalar-invariance premise is supplied.
The old classification/structure and original source inputs remain explicit. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearWholeStabilizerR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 NormalizedLinearSourceCharacterInterfaceR6
open ScalarLabelPointExtensionR6 StandardLinearStabilizerImageR7

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n)

include hE2 hrho hchi hsep hGL hKL hn3 in
theorem automorphism_points (a : SelectorStabilizerGeometryR2.automorphisms chi) :
    ∃ g : GeneralLinearGroup (Fin n) F, ∃ tau : F ≃+* F, ∃ sigma : L ≃+* L,
      (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧ ∃ c : fixedTorus (scalarFrobenius F L) 1,
      (a.val=LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau ∧ (∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (c.val*Units.mapEquiv sigma.toMulEquiv x)=pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x)) ∨
      (a.val=LinearMatrixConjugationR3.specialLinear g*(StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau) ∧ (∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (c.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x)) := by
  obtain ⟨g,tau,he|he⟩ := StandardLinearOuterFactorsR7.full_normal_form F (Fin n) p hKL
    (by simpa only [Fintype.card_fin] using hn3) a.val
  · have hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau) chi=chi := by
      rw [←he]
      exact a.property
    obtain ⟨sigma,hs,c,hc⟩ := SourceLinearConstituentDegreeOneR7.coefficients_points
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
    exact ⟨g,tau,sigma,hs,c,Or.inl ⟨he,hc⟩⟩
  · have hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*(StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)) chi=chi := by
      rw [←he]
      exact a.property
    obtain ⟨sigma,hs,c,hc⟩ := SourceGraphFieldConstituentWeightsR6.Linear.points
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
    exact ⟨g,tau,sigma,hs,c,Or.inr ⟨he,hc⟩⟩

include hE2 hrho hchi hsep hGL hKL hn3 in
theorem image_points (x : StandardLinearStabilizerImageR7.image F (Fin n) chi) :
    ∃ g : GeneralLinearGroup (Fin n) F, ∃ tau : F ≃+* F, ∃ sigma : L ≃+* L,
      (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧ ∃ c : fixedTorus (scalarFrobenius F L) 1,
      (Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau) chi=chi ∧
        projection F (Fin n) (LinearCoefficientAutomorphismsR3.specialLinear tau)=x.val ∧ (∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (c.val*Units.mapEquiv sigma.toMulEquiv x)=pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x)) ∨
      (Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*(StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)) chi=chi ∧
        projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)=x.val ∧ (∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (c.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x)) := by
  obtain ⟨g,tau,hcase⟩ := image_representative F (Fin n) p hKL
    (by simpa only [Fintype.card_fin] using hn3) chi x
  rcases hcase with ⟨hfix,hproj⟩ | ⟨hfix,hproj⟩
  · obtain ⟨sigma,hs,c,hc⟩ := SourceLinearConstituentDegreeOneR7.coefficients_points
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
    exact ⟨g,tau,sigma,hs,c,Or.inl ⟨hfix,hproj,hc⟩⟩
  · obtain ⟨sigma,hs,c,hc⟩ := SourceGraphFieldConstituentWeightsR6.Linear.points
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
    exact ⟨g,tau,sigma,hs,c,Or.inr ⟨hfix,hproj,hc⟩⟩

include hE2 hrho hchi hsep hGL hKL hn3 in
theorem pure_graph_points
    (hgraph : projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈StandardLinearStabilizerImageR7.image F (Fin n) chi) :
    ∃ g : GeneralLinearGroup (Fin n) F,
      Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi ∧
      ∃ z : fixedTorus (scalarFrobenius F L) 1,
        ∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨g,hg⟩ := (pure_graph_mem_iff F (Fin n) p hKL
    (by simpa only [Fintype.card_fin] using hn3) chi).mp hgraph
  obtain ⟨z,hz⟩ := SourceLinearConstituentDegreeOneR7.graph_points h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g hg
  exact ⟨g,hg,z,hz⟩

end Feit.SourceLinearWholeStabilizerR7
