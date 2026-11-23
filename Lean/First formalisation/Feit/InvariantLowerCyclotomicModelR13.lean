import Feit.InvariantLowerFiniteCoverR13
import Feit.FiniteFactorCyclotomicRealizationR2

/-! One Brauer realization of the actual lower finite cover, with one fixed
complex comparison for every original projective operator. The upper action
can be built from this same coefficient model; no upper model is chosen here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.InvariantLowerCyclotomicModelR13

open CentralCocycleExtension ProjectiveMatrixDuality InvariantLowerFiniteCoverR13

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (Feit.conjugationAction L h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover L τ hinv))

local notation "α" => InvariantLowerFiniteCoverR13.cocycle L τ hinv
local notation "ι" => InvariantLowerFiniteCoverR13.complexInclusion L τ hinv
local notation "Q" => InvariantLowerFiniteCoverR13.originalProjective L τ hinv
local notation "q1" => InvariantLowerFiniteCoverR13.original_one L τ hinv
local notation "qm" => InvariantLowerFiniteCoverR13.original_mul L τ hinv
local notation "qn" => InvariantLowerFiniteCoverR13.original_normal L τ hinv

abbrev coverModel :=
  FiniteFactorCyclotomicRealizationR2.coverRepresentation L α ι Q q1 qm τ qn hB

abbrev normal :=
  FiniteFactorCyclotomicRealizationR2.normalRepresentation L α ι Q q1 qm τ qn hB

abbrev projective :=
  FiniteFactorCyclotomicRealizationR2.projective L α ι Q q1 qm τ qn hB

abbrev comparison :=
  FiniteFactorCyclotomicRealizationR2.coverEquiv L α ι Q q1 qm τ qn hB

abbrev normalComparison :=
  FiniteFactorCyclotomicRealizationR2.normalEquiv L α ι Q q1 qm τ qn hB

def coefficientInclusion : Coefficients L τ hinv →* cyclotomicClosureˣ :=
  FiniteFactorCyclotomicRealizationR2.coefficientInclusion ι

@[simp] theorem coefficientInclusion_coe (z : Coefficients L τ hinv) :
    ((coefficientInclusion L τ hinv z : cyclotomicClosure) : ℂ) = (ι z : ℂ) :=
  FiniteFactorCyclotomicRealizationR2.coefficientInclusion_coe ι z

theorem normal_character (l : L) :
    ((normal L τ hinv hB).character l : ℂ) = τ.character l :=
  FiniteFactorCyclotomicRealizationR2.normal_character L α ι Q q1 qm τ qn hB l

theorem normal_absolutely_irreducible : Representation.IsIrreducible
    (coordinateScalarExtension cyclotomicClosure.subtype (normal L τ hinv hB)) :=
  FiniteFactorCyclotomicRealizationR2.normal_absolutely_irreducible L α ι Q q1 qm τ qn hB

@[simp] theorem projective_one : projective L τ hinv hB 1 = 1 :=
  FiniteFactorCyclotomicRealizationR2.projective_one L α ι Q q1 qm τ qn hB

theorem projective_mul (h k : H) :
    projective L τ hinv hB h * projective L τ hinv hB k =
      scalar (coefficientInclusion L τ hinv
        (α (QuotientGroup.mk' L h) (QuotientGroup.mk' L k))) *
          projective L τ hinv hB (h * k) :=
  FiniteFactorCyclotomicRealizationR2.projective_mul L α ι Q q1 qm τ qn hB h k

@[simp] theorem projective_normal (l : L) :
    projective L τ hinv hB l.val = representationMatrixOver (normal L τ hinv hB) l :=
  FiniteFactorCyclotomicRealizationR2.projective_normal L α ι Q q1 qm τ qn hB l

theorem projective_normal_mul (l : L) (h : H) :
    projective L τ hinv hB (l.val * h) =
      representationMatrixOver (normal L τ hinv hB) l * projective L τ hinv hB h :=
  FiniteFactorCyclotomicRealizationR2.projective_normal_mul L α ι Q q1 qm τ qn hB l h

theorem projective_covariance (h : H) (l : L) :
    projective L τ hinv hB h * representationMatrixOver (normal L τ hinv hB) l =
      representationMatrixOver (normal L τ hinv hB)
        (Feit.conjugationAction L h l) * projective L τ hinv hB h :=
  FiniteFactorCyclotomicRealizationR2.projective_covariance L α ι Q q1 qm τ qn hB h l

theorem projective_value (h : H) :
    projective L τ hinv hB h =
      representationMatrixOver (coverModel L τ hinv hB) (baseSection L α h) := rfl

/-- The scalar-extension operator attached to this same coefficient model. -/
def complexProjective (h : H) :
    (Module.End ℂ (Fin (Module.finrank ℂ V) → ℂ))ˣ :=
  (coordinateScalarExtension cyclotomicClosure.subtype (coverModel L τ hinv hB)).asGroupHom
    (baseSection L α h)

/-- One comparison intertwines every h, not only the normal subgroup. -/
theorem comparison_projective (h : H) (v : V) :
    (comparison L τ hinv hB).toLinearEquiv ((Q h : Module.End ℂ V) v) =
      (complexProjective L τ hinv hB h :
        Module.End ℂ (Fin (Module.finrank ℂ V) → ℂ))
          ((comparison L τ hinv hB).toLinearEquiv v) :=
  FiniteFactorCyclotomicRealizationR2.projective_intertwining L α ι Q q1 qm τ qn hB h v

end Feit.InvariantLowerCyclotomicModelR13
