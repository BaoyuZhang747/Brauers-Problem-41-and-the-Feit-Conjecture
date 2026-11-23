import Feit.CocycleLinearization
import Feit.SelectorCyclotomicReturnsR2
import Feit.CocycleCoverSectionR2
import Feit.CoefficientNormalIntertwinersR2

/-! A complex associated projective system with an actual finite factor
group is realized over the concrete cyclotomic closure. The construction
linearizes on its actual finite central cover, chooses one published Brauer
model, and evaluates that same model on the scalar-one section. The original
normal character and the original normalized finite factor are retained.
No cyclotomic associated system is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.FiniteFactorCyclotomicRealizationR2

open CentralCocycleExtension CyclicIrreducibleExtension ProjectiveMatrixDuality
open SelectorCyclotomicReturnsR2

variable {A Z V : Type} [Group A] [Finite A] [CommGroup Z] [Finite Z]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* ℂˣ)
  (P : A → (Module.End ℂ V)ˣ) (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b =
    scalarUnit (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
  (hPN : ∀ n : N, P n.val = ρ.asGroupHom n)

abbrev complexCover : Representation ℂ (Extension N α) V :=
  CocycleLinearization.representation N α ι P hP1 hPmul

include hPN in
omit [Finite A] [Finite Z] [FiniteDimensional ℂ V] in
theorem complexCover_irreducible :
    Representation.IsIrreducible (complexCover N α ι P hP1 hPmul) :=
  CocycleLinearization.representation_irreducible N α ι P hP1 hPmul ρ hPN

variable (hG : BrauerRealisationInput (Extension N α))

/-- The one fixed coefficient realization of the actual cover. -/
def coverRepresentation :
    Representation cyclotomicClosure (Extension N α)
      (Fin (Module.finrank ℂ V) → cyclotomicClosure) := by
  letI := complexCover_irreducible N α ι P hP1 hPmul ρ hPN
  exact model (complexCover N α ι P hP1 hPmul) hG

def coverEquiv : Representation.Equiv (complexCover N α ι P hP1 hPmul)
    (coordinateScalarExtension cyclotomicClosure.subtype
      (coverRepresentation N α ι P hP1 hPmul ρ hPN hG)) := by
  letI := complexCover_irreducible N α ι P hP1 hPmul ρ hPN
  exact modelEquiv (complexCover N α ι P hP1 hPmul) hG

def normalRepresentation : Representation cyclotomicClosure N
    (Fin (Module.finrank ℂ V) → cyclotomicClosure) :=
  (coverRepresentation N α ι P hP1 hPmul ρ hPN hG).comp (normalInclusion N α)

/-- Restriction of the fixed cover intertwiner identifies the original
normal representation, not merely an unrelated equal-degree character. -/
def normalEquiv : Representation.Equiv ρ
    (coordinateScalarExtension cyclotomicClosure.subtype
      (normalRepresentation N α ι P hP1 hPmul ρ hPN hG)) := by
  let e := coverEquiv N α ι P hP1 hPmul ρ hPN hG
  refine Representation.Equiv.mk e.toLinearEquiv ?_
  intro n
  apply LinearMap.ext
  intro v
  have he := LinearMap.congr_fun
    (e.toIntertwiningMap.isIntertwining' (normalInclusion N α n)) v
  rw [CocycleLinearization.representation_normal N α ι P hP1 hPmul ρ hPN] at he
  exact he

omit [Finite A] [Finite Z] in
theorem normal_absolutely_irreducible : Representation.IsIrreducible
    (coordinateScalarExtension cyclotomicClosure.subtype
      (normalRepresentation N α ι P hP1 hPmul ρ hPN hG)) :=
  isIrreducible_of_representationEquiv (normalEquiv N α ι P hP1 hPmul ρ hPN hG).symm

theorem normal_character (n : N) :
    ((normalRepresentation N α ι P hP1 hPmul ρ hPN hG).character n : ℂ) = ρ.character n := by
  let := complexCover_irreducible N α ι P hP1 hPmul ρ hPN
  change ((model (complexCover N α ι P hP1 hPmul) hG).character (normalInclusion N α n) : ℂ) = _
  rw [model_character]
  exact congrArg (LinearMap.trace ℂ V)
    (CocycleLinearization.representation_normal N α ι P hP1 hPmul ρ hPN n)

include ρ in
omit [Finite A] [Finite Z] [N.Normal] in
theorem dimension_pos : 0 < Module.finrank ℂ V :=
  (ordinaryRealization ρ).degree_pos

/-- The original coefficient homomorphism lifted to the cyclotomic closure. -/
def coefficientInclusion : Z →* cyclotomicClosureˣ := LinearCharacterGalois.closure ι

@[simp] theorem coefficientInclusion_coe (z : Z) :
    ((coefficientInclusion ι z : cyclotomicClosure) : ℂ) = (ι z : ℂ) :=
  LinearCharacterGalois.closure_coe ι z

omit [Finite A] in
theorem cover_central (z : Z) :
    coverRepresentation N α ι P hP1 hPmul ρ hPN hG (centralInclusion N α z) =
      (coefficientInclusion ι z : cyclotomicClosure) •
        (1 : Module.End cyclotomicClosure (Fin (Module.finrank ℂ V) → cyclotomicClosure)) := by
  let := complexCover_irreducible N α ι P hP1 hPmul ρ hPN
  apply model_scalar (complexCover N α ι P hP1 hPmul) hG
  simpa only [coefficientInclusion_coe] using
    CocycleLinearization.representation_central N α ι P hP1 hPmul z

/-- The scalar-one section extracts actual associated matrices from the
one fixed coefficient model. -/
def projective (a : A) :
    (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) cyclotomicClosure)ˣ :=
  representationMatrixOver (coverRepresentation N α ι P hP1 hPmul ρ hPN hG)
    (baseSection N α a)

omit [Finite A] [Finite Z] in
@[simp] theorem projective_one : projective N α ι P hP1 hPmul ρ hPN hG 1 = 1 := by
  unfold projective
  rw [baseSection_one, map_one]

omit [Finite A] in
theorem projective_mul (a b : A) :
    projective N α ι P hP1 hPmul ρ hPN hG a *
        projective N α ι P hP1 hPmul ρ hPN hG b =
      scalar (coefficientInclusion ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) *
        projective N α ι P hP1 hPmul ρ hPN hG (a * b) := by
  have hc (z : Z) : representationMatrixOver
      (coverRepresentation N α ι P hP1 hPmul ρ hPN hG) (centralInclusion N α z) =
        scalar (coefficientInclusion ι z) := by
    apply Units.ext
    rw [representationMatrixOver_coe, cover_central]
    simp only [map_smul, map_one, scalar_coe]
  unfold projective
  rw [← map_mul, baseSection_mul, map_mul, hc]

omit [Finite A] [Finite Z] in
@[simp] theorem projective_normal (n : N) :
    projective N α ι P hP1 hPmul ρ hPN hG n.val =
      representationMatrixOver (normalRepresentation N α ι P hP1 hPmul ρ hPN hG) n := by
  exact (representationMatrixOver_comp
    (coverRepresentation N α ι P hP1 hPmul ρ hPN hG) (normalInclusion N α) n).symm

omit [Finite A] [Finite Z] in
/-- The same single complex intertwiner identifies every extracted operator
with the original complex projective system. -/
theorem projective_intertwining (a : A) (v : V) :
    (coverEquiv N α ι P hP1 hPmul ρ hPN hG).toLinearEquiv ((P a : Module.End ℂ V) v) =
      coordinateScalarExtension cyclotomicClosure.subtype
        (coverRepresentation N α ι P hP1 hPmul ρ hPN hG) (baseSection N α a)
          ((coverEquiv N α ι P hP1 hPmul ρ hPN hG).toLinearEquiv v) := by
  have he := LinearMap.congr_fun
    ((coverEquiv N α ι P hP1 hPmul ρ hPN hG).toIntertwiningMap.isIntertwining'
      (baseSection N α a)) v
  simpa only [CocycleLinearization.representation_apply, baseSection, map_one,
    Units.val_one, one_smul, LinearMap.comp_apply,
    Representation.Equiv.toLinearEquiv_apply, Representation.IntertwiningMap.toLinearMap_apply] using he

omit [Finite A] in
theorem projective_normal_mul (n : N) (a : A) :
    projective N α ι P hP1 hPmul ρ hPN hG (n.val * a) =
      representationMatrixOver (normalRepresentation N α ι P hP1 hPmul ρ hPN hG) n *
        projective N α ι P hP1 hPmul ρ hPN hG a := by
  have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  have he := projective_mul N α ι P hP1 hPmul ρ hPN hG n.val a
  rw [hn, α.one_left, map_one, map_one, one_mul, projective_normal] at he
  exact he.symm

omit [Finite A] in
theorem projective_mul_normal (a : A) (n : N) :
    projective N α ι P hP1 hPmul ρ hPN hG (a * n.val) =
      projective N α ι P hP1 hPmul ρ hPN hG a *
        representationMatrixOver (normalRepresentation N α ι P hP1 hPmul ρ hPN hG) n := by
  have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  have he := projective_mul N α ι P hP1 hPmul ρ hPN hG a n.val
  rw [hn, α.one_right, map_one, map_one, one_mul, projective_normal] at he
  exact he.symm

omit [Finite A] in
theorem projective_covariance (a : A) (n : N) :
    projective N α ι P hP1 hPmul ρ hPN hG a *
        representationMatrixOver (normalRepresentation N α ι P hP1 hPmul ρ hPN hG) n =
      representationMatrixOver (normalRepresentation N α ι P hP1 hPmul ρ hPN hG)
        (conjugationAction N a n) * projective N α ι P hP1 hPmul ρ hPN hG a := by
  rw [← projective_mul_normal, ← projective_normal_mul]
  congr 1
  simp [conjugationAction_apply_coe, mul_assoc]

omit [Finite A] [Finite Z] in
theorem projective_scalar (a : A) (z : cyclotomicClosureˣ)
    (hz : (P a : Module.End ℂ V) = ((z : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ V)) :
    projective N α ι P hP1 hPmul ρ hPN hG a = scalar z := by
  let := complexCover_irreducible N α ι P hP1 hPmul ρ hPN
  have hc := model_scalar (complexCover N α ι P hP1 hPmul) hG (baseSection N α a) z (by
    simpa only [complexCover, CocycleLinearization.representation_apply, baseSection,
      map_one, Units.val_one, one_smul] using hz)
  apply Units.ext
  change LinearMap.toMatrixAlgEquiv'
    (coverRepresentation N α ι P hP1 hPmul ρ hPN hG (baseSection N α a)) = _
  rw [show coverRepresentation N α ι P hP1 hPmul ρ hPN hG (baseSection N α a) =
      (z : cyclotomicClosure) • 1 from hc]
  simp only [map_smul, map_one, scalar_coe]

end Feit.FiniteFactorCyclotomicRealizationR2
