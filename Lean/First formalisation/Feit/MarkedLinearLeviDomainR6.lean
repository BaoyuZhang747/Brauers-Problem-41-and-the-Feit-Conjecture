import Feit.MarkedLinearLeviActionFactorsR6
import Feit.MarkedLinearPacketCovarianceR6
import Feit.GreenAllRankDomainR6

/-! Actual coefficient and corrected graph actions on the marked GL Levi
canonical product. The corrected graph swaps the two equal outside factors;
the middle character is allowed to have rank zero. -/

noncomputable section
namespace Feit.MarkedLinearLeviDomainR6
open MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6
open MarkedLinearLeviActionFactorsR6 MarkedLinearPacketCovarianceR6
open MatrixGraphFrobeniusR3 FiniteTorusDualLabelsR3
open FiniteDualGreenDomainR6 MatrixPrimaryDomainR6 GreenAllRankDomainR6

variable (F : Type) [Field F] (l v : ℕ)

def coefficientLevi (tau : F ≃+* F) : MulAut (levi F l v) :=
  leviAutomorphism F l v (coefficients tau) (MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff F l v tau)

def graphLevi : MulAut (levi F l v) :=
  leviAutomorphism F l v (MarkedLinearGraphAutomorphismR6.graph F l v)
    (MarkedLinearGraphAutomorphismR6.levi_mem_iff F l v)

theorem factors_coefficients (tau : F ≃+* F) (g : levi F l v) :
    leviEquiv F l v (coefficientLevi F l v tau g) =
      (coefficients tau (leviEquiv F l v g).1,
        coefficients tau (leviEquiv F l v g).2.1,coefficients tau (leviEquiv F l v g).2.2) := by
  apply Prod.ext
  · apply Units.ext; rfl
  · apply Prod.ext <;> apply Units.ext <;> rfl

theorem factors_graph (g : levi F l v) :
    leviEquiv F l v (graphLevi F l v g) =
      (inverseTranspose (leviEquiv F l v g).2.2,
        inverseTranspose (leviEquiv F l v g).2.1,inverseTranspose (leviEquiv F l v g).1) := by
  apply Prod.ext
  · apply Units.ext; rfl
  · apply Prod.ext <;> apply Units.ext <;> rfl

variable [Finite F] (L : Type) [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

theorem canonical_coefficients (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (a : LinearLabels F L l) (b : LinearLabels F L v) :
    canonical F L l v h hb hJordan hGL
      (linearLabels F L (Units.mapEquiv sigma.toMulEquiv) (units_commute_frobenius F L sigma) l a)
      (linearLabels F L (Units.mapEquiv sigma.toMulEquiv) (units_commute_frobenius F L sigma) v b) =
      Irr.automorphism (coefficientLevi F l v tau) (canonical F L l v h hb hJordan hGL a b) := by
  apply Irr.ext
  intro g
  obtain ⟨g,rfl⟩ := (coefficientLevi F l v tau).surjective g
  rw [Irr.automorphism_apply,MulEquiv.symm_apply_apply]
  simp only [canonical_apply,factors_coefficients,
    linearFull_coefficients h hb hJordan hGL F L l tau sigma hs,
    linearFull_coefficients h hb hJordan hGL F L v tau sigma hs,
    Irr.automorphism_apply,MulEquiv.symm_apply_apply]

theorem canonical_graph (a : LinearLabels F L l) (b : LinearLabels F L v) :
    canonical F L l v h hb hJordan hGL
      (linearLabels F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L) l a)
      (linearLabels F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L) v b) =
      Irr.automorphism (graphLevi F l v) (canonical F L l v h hb hJordan hGL a b) := by
  apply Irr.ext
  intro g
  obtain ⟨g,rfl⟩ := (graphLevi F l v).surjective g
  rw [Irr.automorphism_apply,MulEquiv.symm_apply_apply]
  simp only [canonical_apply,factors_graph,linearFull_inverseTranspose,
    Irr.automorphism_apply,MulEquiv.symm_apply_apply]
  ac_rfl

end Feit.MarkedLinearLeviDomainR6
