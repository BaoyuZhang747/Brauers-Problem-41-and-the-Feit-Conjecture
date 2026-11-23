import Feit.CentralCocycleSubgroups
import Feit.CyclicIrreducibleExtensionScalar
import Feit.WreathTensorIrreducibility

/-!
# Linearizing projective operators on the actual central cocycle cover

The convention is positive: P(a)P(b) = alpha(aN,bN)P(ab), and the cover
multiplies coefficients by alpha. Thus the genuine operator is zP(a).
Actual normal irreducibility, rather than an extension-existence premise,
implies irreducibility of the constructed representation.
-/

noncomputable section
namespace Feit.CocycleLinearization
open CentralCocycleExtension CyclicIrreducibleExtension

variable {Z V : Type*} [CommGroup Z] [AddCommGroup V] [Module ℂ V]

/-- The multiplication calculation used for both common-cover representations. -/
theorem scalar_projective_mul (ι : Z →* ℂˣ) (z w c : Z)
    (p q r : (Module.End ℂ V)ˣ) (hp : p * q = scalarUnit (ι c) * r) :
    scalarUnit (ι (z * w * c)) * r =
      (scalarUnit (ι z) * p) * (scalarUnit (ι w) * q) := by
  simp only [map_mul]
  rw [mul_assoc (scalarUnit (ι z) * scalarUnit (ι w)), ← hp]
  calc
    (scalarUnit (ι z) * scalarUnit (ι w)) * (p * q) =
        scalarUnit (ι z) * (scalarUnit (ι w) * p) * q := by simp only [mul_assoc]
    _ = scalarUnit (ι z) * (p * scalarUnit (ι w)) * q := by
      rw [(scalarUnit_commute (ι w) p).eq]
    _ = _ := by simp only [mul_assoc]

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* ℂˣ)
  (P : A → (Module.End ℂ V)ˣ) (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b =
    scalarUnit (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))

/-- A genuine unit-valued representation on the original vector space. -/
def unitsRepresentation : Extension N α →* (Module.End ℂ V)ˣ where
  toFun x := scalarUnit (ι x.scalar) * P x.base
  map_one' := by simp only [one_scalar, one_base, hP1, map_one, one_mul]
  map_mul' x y := scalar_projective_mul ι x.scalar y.scalar
    (α (QuotientGroup.mk' N x.base) (QuotientGroup.mk' N y.base))
    (P x.base) (P y.base) (P (x.base * y.base)) (hPmul x.base y.base)

def representation : Representation ℂ (Extension N α) V :=
  (Units.coeHom (Module.End ℂ V)).comp (unitsRepresentation N α ι P hP1 hPmul)

@[simp] theorem representation_apply (x : Extension N α) :
    representation N α ι P hP1 hPmul x = (ι x.scalar : ℂ) • (P x.base : Module.End ℂ V) := by
  change (scalarUnit (ι x.scalar) * P x.base : (Module.End ℂ V)ˣ).val = _
  simp only [Units.val_mul, scalarUnit_coe, smul_mul_assoc, one_mul]

@[simp] theorem unitsRepresentation_central (z : Z) :
    unitsRepresentation N α ι P hP1 hPmul (centralInclusion N α z) = scalarUnit (ι z) := by
  change scalarUnit (ι z) * P 1 = scalarUnit (ι z)
  rw [hP1, mul_one]

@[simp] theorem representation_central (z : Z) :
    representation N α ι P hP1 hPmul (centralInclusion N α z) =
      (ι z : ℂ) • (1 : Module.End ℂ V) := by
  change (unitsRepresentation N α ι P hP1 hPmul (centralInclusion N α z)).val = _
  rw [unitsRepresentation_central, scalarUnit_coe]

variable (ρ : Representation ℂ N V)
  (hPN : ∀ n : N, P (n : A) = ρ.asGroupHom n)

include hPN

@[simp] theorem representation_normal (n : N) :
    representation N α ι P hP1 hPmul (normalInclusion N α n) = ρ n := by
  rw [representation_apply]
  simp only [normalInclusion_scalar, normalInclusion_base, map_one, Units.val_one,
    one_smul, hPN]
  rfl

theorem representation_comp_normal :
    (representation N α ι P hP1 hPmul).comp (normalInclusion N α) = ρ := by
  apply MonoidHom.ext
  exact representation_normal N α ι P hP1 hPmul ρ hPN

theorem representation_irreducible [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (representation N α ι P hP1 hPmul) := by
  haveI : Representation.IsIrreducible
      ((representation N α ι P hP1 hPmul).comp (normalInclusion N α)) := by
    rw [representation_comp_normal N α ι P hP1 hPmul ρ hPN]
    infer_instance
  exact WreathTensor.irreducible_of_comp _ (normalInclusion N α)

variable [FiniteDimensional ℂ V] [Representation.IsIrreducible ρ]

/-- The same construction produces an actual irreducible ordinary character. -/
def character : Irr (Extension N α) := by
  letI := representation_irreducible N α ι P hP1 hPmul ρ hPN
  exact Irr.ofOrdinary (ordinaryRealization (representation N α ι P hP1 hPmul))

theorem character_apply (x : Extension N α) :
    character N α ι P hP1 hPmul ρ hPN x =
      (representation N α ι P hP1 hPmul).character x := by
  letI := representation_irreducible N α ι P hP1 hPmul ρ hPN
  exact congrFun (ordinaryRealization_character (representation N α ι P hP1 hPmul)) x

@[simp] theorem character_normal (n : N) :
    character N α ι P hP1 hPmul ρ hPN (normalInclusion N α n) = ρ.character n := by
  rw [character_apply]
  unfold Representation.character
  rw [representation_normal N α ι P hP1 hPmul ρ hPN]

theorem character_normal_subgroup (n : normal N α) :
    character N α ι P hP1 hPmul ρ hPN n.val =
      ρ.character ((normalEquiv N α).symm n) := by
  have he : normalInclusion N α ((normalEquiv N α).symm n) = n.val :=
    congrArg Subtype.val ((normalEquiv N α).apply_symm_apply n)
  rw [← he, character_normal]

end Feit.CocycleLinearization
