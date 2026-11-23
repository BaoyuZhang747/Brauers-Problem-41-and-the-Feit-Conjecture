import Feit.MarkedUnitaryStandardAutomorphismsR6
import Feit.MarkedUnitarySpecialNormalizerR6

/-! The actual marked SU subgroup is fixed by the constructed field maps
and corrected graph. Their standard transports are literal semilinear maps. -/

noncomputable section
namespace Feit.MarkedUnitarySpecialAutomorphismsR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryAutomorphismsR6 MarkedUnitaryStandardAutomorphismsR6
open MarkedUnitarySpecialNormalizerR6 MatrixGraphFrobeniusR3
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryGroupR3
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ) (τ : K ≃+* K)

theorem specialParabolic_coefficients_iff (g : special F K hquad l v) :
    specialAutomorphism F K hquad l v τ g ∈ specialParabolic F K hquad l v ↔
      g ∈ specialParabolic F K hquad l v := by
  change coefficients τ g.val.val ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v ↔
    g.val.val ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v
  exact coefficients_parabolic_iff F K hquad l v τ g.val.val

def specialGraph : MulAut (special F K hquad l v) :=
  specialAutomorphism F K hquad l v (sigma F K hquad).toRingEquiv

theorem specialGraph_val (g : special F K hquad l v) :
    (specialGraph F K hquad l v g).val.val =
      MarkedLinearGraphAutomorphismR6.graph K l v g.val.val :=
  (graph_eq_coefficients F K hquad l v g.val).symm

theorem specialParabolic_graph_iff (g : special F K hquad l v) :
    specialGraph F K hquad l v g ∈ specialParabolic F K hquad l v ↔
      g ∈ specialParabolic F K hquad l v :=
  specialParabolic_coefficients_iff F K hquad l v (sigma F K hquad).toRingEquiv g

theorem specialEquiv_coefficients (g : special F K hquad l v) :
    (specialEquiv F K hquad l v (specialAutomorphism F K hquad l v τ g)).val =
      correction F K hquad l v τ * coefficients τ (specialEquiv F K hquad l v g).val *
        (correction F K hquad l v τ)⁻¹ := by
  change (standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v τ g.val)).val =
    correction F K hquad l v τ * coefficients τ (standardEquiv F K hquad l v g.val).val * _
  exact standardEquiv_coefficients F K hquad l v τ g.val

def standardSpecialAutomorphism : MulAut (standardSU F K hquad (2*l+v)) :=
  ((specialEquiv F K hquad l v).symm.trans (specialAutomorphism F K hquad l v τ)).trans
    (specialEquiv F K hquad l v)

theorem standardSpecialAutomorphism_semilinear : standardSpecialAutomorphism F K hquad l v τ =
    StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad (2*l+v)
      (correctionInGU F K hquad l v τ) τ := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change (specialEquiv F K hquad l v (specialAutomorphism F K hquad l v τ
    ((specialEquiv F K hquad l v).symm g))).val = _
  rw [specialEquiv_coefficients, MulEquiv.apply_symm_apply]
  rfl

theorem standardSpecialAutomorphism_mem_generated : standardSpecialAutomorphism F K hquad l v τ ∈
    StandardSpecialUnitaryAutomorphismsR3.generated F K hquad (2*l+v) := by
  rw [standardSpecialAutomorphism_semilinear]
  exact StandardSpecialUnitaryAutomorphismsR3.semilinear_mem F K hquad (2*l+v) _ τ

theorem standardSpecialParabolic_mem_iff (g : standardSU F K hquad (2*l+v)) :
    standardSpecialAutomorphism F K hquad l v τ g ∈ standardSpecialParabolic F K hquad l v ↔
      g ∈ standardSpecialParabolic F K hquad l v := by
  obtain ⟨u,rfl⟩ := (specialEquiv F K hquad l v).surjective g
  change specialEquiv F K hquad l v (specialAutomorphism F K hquad l v τ
      ((specialEquiv F K hquad l v).symm (specialEquiv F K hquad l v u))) ∈
      (specialParabolic F K hquad l v).map (specialEquiv F K hquad l v).toMonoidHom ↔
    specialEquiv F K hquad l v u ∈
      (specialParabolic F K hquad l v).map (specialEquiv F K hquad l v).toMonoidHom
  rw [MulEquiv.symm_apply_apply]
  exact (Subgroup.mem_map_iff_mem (f := (specialEquiv F K hquad l v).toMonoidHom)
    (specialEquiv F K hquad l v).injective).trans
      ((specialParabolic_coefficients_iff F K hquad l v τ u).trans
        (Subgroup.mem_map_iff_mem (f := (specialEquiv F K hquad l v).toMonoidHom)
          (specialEquiv F K hquad l v).injective).symm)

end Feit.MarkedUnitarySpecialAutomorphismsR6
