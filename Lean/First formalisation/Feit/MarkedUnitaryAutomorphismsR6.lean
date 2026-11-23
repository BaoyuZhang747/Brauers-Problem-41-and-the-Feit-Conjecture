import Feit.MarkedLinearCoefficientAutomorphismsR6
import Feit.MarkedLinearGraphAutomorphismR6
import Feit.MarkedUnitaryRadicalNormalizerR6
import Feit.StandardGeneralUnitaryAutomorphismsR3

/-! Genuine field and explicitly corrected graph automorphisms of the
marked hyperbolic GU preserve the original flag, paired Levi and radical. -/

noncomputable section
namespace Feit.MarkedUnitaryAutomorphismsR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryParabolicProjectionR6
open MatrixGraphFrobeniusR3 QuadraticFiniteFieldTraceOneR2
open FiniteHeisenbergIsomorphismR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

theorem twisted_coefficients (τ : K ≃+* K) (g : ambient K l v) :
    twisted (sigma F K hquad).toRingEquiv (formUnit K l v) (coefficients τ g) =
      coefficients τ (twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g) := by
  apply Units.ext
  ext i j
  rw [twisted_entry]
  change sigma F K hquad (τ (g.inv ((reversal l v) j) ((reversal l v) i))) =
    τ ((twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g).val i j)
  rw [twisted_entry]
  exact CenteredUnitaryCoefficientGroupsR3.sigma_commute F K hquad τ _

theorem coefficients_mem_iff (τ : K ≃+* K) (g : ambient K l v) :
    coefficients τ g ∈ hyperbolicGU F K hquad l v ↔ g ∈ hyperbolicGU F K hquad l v := by
  change twisted (sigma F K hquad).toRingEquiv (formUnit K l v) (coefficients τ g) =
    coefficients τ g ↔ twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g = g
  rw [twisted_coefficients]
  exact (coefficients τ).injective.eq_iff

theorem twisted_eq_graph_coefficients (g : ambient K l v) :
    twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g =
      MarkedLinearGraphAutomorphismR6.graph K l v (coefficients (sigma F K hquad).toRingEquiv g) := by
  apply Units.ext
  ext i j
  rw [twisted_entry, MarkedLinearGraphAutomorphismR6.graph_entry]
  rfl

theorem graph_eq_coefficients (g : hyperbolicGU F K hquad l v) :
    MarkedLinearGraphAutomorphismR6.graph K l v g.val =
      coefficients (sigma F K hquad).toRingEquiv g.val := by
  have hg := g.property
  change twisted (sigma F K hquad).toRingEquiv (formUnit K l v) g.val = g.val at hg
  rw [twisted_eq_graph_coefficients] at hg
  have he := congrArg (MarkedLinearGraphAutomorphismR6.graph K l v) hg
  rw [MarkedLinearGraphAutomorphismR6.graph_involutive K l v] at he
  exact he.symm

theorem graph_preserved (g : ambient K l v) (hg : g ∈ hyperbolicGU F K hquad l v) :
    MarkedLinearGraphAutomorphismR6.graph K l v g ∈ hyperbolicGU F K hquad l v := by
  rw [graph_eq_coefficients F K hquad l v ⟨g,hg⟩]
  exact (coefficients_mem_iff F K hquad l v _ g).mpr hg

theorem graph_mem_iff (g : ambient K l v) :
    MarkedLinearGraphAutomorphismR6.graph K l v g ∈ hyperbolicGU F K hquad l v ↔
      g ∈ hyperbolicGU F K hquad l v := by
  refine ⟨fun hg => ?_, graph_preserved F K hquad l v g⟩
  have h := graph_preserved F K hquad l v _ hg
  rw [MarkedLinearGraphAutomorphismR6.graph_involutive K l v] at h
  exact h

theorem coefficients_parabolic_iff (τ : K ≃+* K) (g : ambient K l v) :
    coefficients τ g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v ↔
      g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (MarkedLinearCoefficientAutomorphismsR6.parabolic_mem_iff K l v τ g)
    (coefficients_mem_iff F K hquad l v τ g)

theorem coefficients_levi_iff (τ : K ≃+* K) (g : ambient K l v) :
    coefficients τ g ∈ unitaryLevi F K hquad l v ↔ g ∈ unitaryLevi F K hquad l v := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff K l v τ g)
    (coefficients_mem_iff F K hquad l v τ g)

theorem coefficients_radical_iff (τ : K ≃+* K) (g : ambient K l v) :
    coefficients τ g ∈ unipotentRadical F K hquad l v ↔ g ∈ unipotentRadical F K hquad l v := by
  rw [unipotentRadical_eq_inter]
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (MarkedLinearCoefficientAutomorphismsR6.radical_mem_iff K l v τ g)
    (coefficients_mem_iff F K hquad l v τ g)

theorem graph_parabolic_iff (g : ambient K l v) :
    MarkedLinearGraphAutomorphismR6.graph K l v g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v ↔
      g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (MarkedLinearGraphAutomorphismR6.parabolic_mem_iff K l v g)
    (graph_mem_iff F K hquad l v g)

theorem graph_levi_iff (g : ambient K l v) :
    MarkedLinearGraphAutomorphismR6.graph K l v g ∈ unitaryLevi F K hquad l v ↔
      g ∈ unitaryLevi F K hquad l v := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (MarkedLinearGraphAutomorphismR6.levi_mem_iff K l v g)
    (graph_mem_iff F K hquad l v g)

theorem graph_radical_iff (g : ambient K l v) :
    MarkedLinearGraphAutomorphismR6.graph K l v g ∈ unipotentRadical F K hquad l v ↔
      g ∈ unipotentRadical F K hquad l v := by
  rw [unipotentRadical_eq_inter]
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (MarkedLinearGraphAutomorphismR6.radical_mem_iff K l v g)
    (graph_mem_iff F K hquad l v g)

def coefficientAutomorphism (τ : K ≃+* K) : MulAut (hyperbolicGU F K hquad l v) :=
  restriction _ _ (coefficients τ) (coefficients_mem_iff F K hquad l v τ)

def graphAutomorphism : MulAut (hyperbolicGU F K hquad l v) :=
  restriction _ _ (MarkedLinearGraphAutomorphismR6.graph K l v) (graph_mem_iff F K hquad l v)

theorem coefficientAutomorphism_val (τ : K ≃+* K) (g : hyperbolicGU F K hquad l v) :
    (coefficientAutomorphism F K hquad l v τ g).val = coefficients τ g.val := rfl

theorem graphAutomorphism_val (g : hyperbolicGU F K hquad l v) :
    (graphAutomorphism F K hquad l v g).val = MarkedLinearGraphAutomorphismR6.graph K l v g.val := rfl

end Feit.MarkedUnitaryAutomorphismsR6
