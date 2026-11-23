import Feit.CocycleLinearization
import Feit.CentralCocycleIntersection

/-! Linearizing the lower projective operators on the full preimage of H in the common cover. -/

noncomputable section
namespace Feit.CocycleLinearization
open CentralCocycleExtension CyclicIrreducibleExtension

variable {A Z V : Type*} [Group A] [CommGroup Z] [AddCommGroup V] [Module ℂ V]
  (N : Subgroup A) [N.Normal] (α : NormalizedCentralCocycle (A ⧸ N) Z)
  (H : Subgroup A) (ι : Z →* ℂˣ)
  (P : H → (Module.End ℂ V)ˣ) (hP1 : P 1 = 1)
  (hPmul : ∀ a b : H, P a * P b =
    scalarUnit (ι (α (QuotientGroup.mk' N (a : A)) (QuotientGroup.mk' N (b : A)))) * P (a * b))

def lowerUnitsRepresentation : lower N α H →* (Module.End ℂ V)ˣ where
  toFun x := scalarUnit (ι x.val.scalar) * P (lowerProjection N α H x)
  map_one' := by
    change scalarUnit (ι 1) * P 1 = 1
    rw [map_one, map_one, hP1, one_mul]
  map_mul' x y := scalar_projective_mul ι x.val.scalar y.val.scalar
    (α (QuotientGroup.mk' N x.val.base) (QuotientGroup.mk' N y.val.base))
    (P (lowerProjection N α H x)) (P (lowerProjection N α H y))
    (P (lowerProjection N α H (x * y)))
    (hPmul (lowerProjection N α H x) (lowerProjection N α H y))

def lowerRepresentation : Representation ℂ (lower N α H) V :=
  (Units.coeHom (Module.End ℂ V)).comp (lowerUnitsRepresentation N α H ι P hP1 hPmul)

@[simp] theorem lowerRepresentation_apply (x : lower N α H) :
    lowerRepresentation N α H ι P hP1 hPmul x =
      (ι x.val.scalar : ℂ) • (P (lowerProjection N α H x) : Module.End ℂ V) := by
  change (scalarUnit (ι x.val.scalar) * P (lowerProjection N α H x) : (Module.End ℂ V)ˣ).val = _
  simp only [Units.val_mul, scalarUnit_coe, smul_mul_assoc, one_mul]

def lowerCentralInclusion : Z →* lower N α H where
  toFun z := ⟨centralInclusion N α z, H.one_mem⟩
  map_one' := rfl
  map_mul' z w := Subtype.ext ((centralInclusion N α).map_mul z w)

@[simp] theorem lowerRepresentation_central (z : Z) :
    lowerRepresentation N α H ι P hP1 hPmul (lowerCentralInclusion N α H z) =
      (ι z : ℂ) • (1 : Module.End ℂ V) := by
  rw [lowerRepresentation_apply]
  change (ι z : ℂ) • (P 1 : Module.End ℂ V) = _
  rw [hP1]
  rfl

variable (ρ : Representation ℂ (N.subgroupOf H) V)
  (hPM : ∀ m : N.subgroupOf H, P (m : H) = ρ.asGroupHom m)
include hPM

@[simp] theorem lowerRepresentation_normal (m : N.subgroupOf H) :
    lowerRepresentation N α H ι P hP1 hPmul (lowerNormalInclusion N α H m) = ρ m := by
  rw [lowerRepresentation_apply, lowerProjection_normal]
  change (ι 1 : ℂ) • (P (m : H) : Module.End ℂ V) = ρ m
  rw [map_one, Units.val_one, one_smul, hPM]
  rfl

theorem lowerRepresentation_comp_normal :
    (lowerRepresentation N α H ι P hP1 hPmul).comp (lowerNormalInclusion N α H) = ρ := by
  apply MonoidHom.ext
  exact lowerRepresentation_normal N α H ι P hP1 hPmul ρ hPM

theorem lowerRepresentation_irreducible [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (lowerRepresentation N α H ι P hP1 hPmul) := by
  haveI : Representation.IsIrreducible
      ((lowerRepresentation N α H ι P hP1 hPmul).comp (lowerNormalInclusion N α H)) := by
    rw [lowerRepresentation_comp_normal N α H ι P hP1 hPmul ρ hPM]
    infer_instance
  exact WreathTensor.irreducible_of_comp _ (lowerNormalInclusion N α H)

variable [FiniteDimensional ℂ V] [Representation.IsIrreducible ρ]

def lowerCharacter : Irr (lower N α H) := by
  letI := lowerRepresentation_irreducible N α H ι P hP1 hPmul ρ hPM
  exact Irr.ofOrdinary (ordinaryRealization (lowerRepresentation N α H ι P hP1 hPmul))

theorem lowerCharacter_apply (x : lower N α H) :
    lowerCharacter N α H ι P hP1 hPmul ρ hPM x =
      (lowerRepresentation N α H ι P hP1 hPmul).character x := by
  letI := lowerRepresentation_irreducible N α H ι P hP1 hPmul ρ hPM
  exact congrFun (ordinaryRealization_character (lowerRepresentation N α H ι P hP1 hPmul)) x

@[simp] theorem lowerCharacter_normal (m : N.subgroupOf H) :
    lowerCharacter N α H ι P hP1 hPmul ρ hPM (lowerNormalInclusion N α H m) = ρ.character m := by
  rw [lowerCharacter_apply]
  unfold Representation.character
  rw [lowerRepresentation_normal N α H ι P hP1 hPmul ρ hPM]

theorem lowerCharacter_normal_subgroup (m : (normal N α).subgroupOf (lower N α H)) :
    lowerCharacter N α H ι P hP1 hPmul ρ hPM m.val =
      ρ.character (intersectionEquiv N α H m) := by
  have he : lowerNormalInclusion N α H (intersectionEquiv N α H m) = m.val :=
    congrArg Subtype.val ((intersectionEquiv N α H).symm_apply_apply m)
  rw [← he, lowerCharacter_normal]

end Feit.CocycleLinearization
