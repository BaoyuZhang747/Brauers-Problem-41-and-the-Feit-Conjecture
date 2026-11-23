import Feit.MatrixCocycleCoverR2
import Feit.CoefficientNormalIntertwinersR2
import Feit.CocycleCoverSectionR2
import Feit.WreathTensorIrreducibility

/-! The normal restriction, actual complex realization, and scalar loci of
the ordinary representation constructed from fixed projective matrices. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixCoverNormalRealizationR2
open CentralCocycleExtension ProjectiveMatrixDuality MatrixCocycleCoverR2

variable {A Z K : Type*} [Group A] [CommGroup Z] [Field K]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* Kˣ)
  {r : ℕ} (P : A → (Matrix (Fin r) (Fin r) K)ˣ)
  (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))

theorem upperRepresentation_normal (ρ : Representation K N (Fin r → K))
    (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n) (n : N) :
    upperRepresentation N α ι P hP1 hPmul (normalInclusion N α n) = ρ n := by
  apply LinearMap.toMatrix'.injective
  rw [upperRepresentation_matrix, upperUnits_normal, hPN]
  rfl

theorem upperRepresentation_normal_comp (ρ : Representation K N (Fin r → K))
    (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n) :
    (upperRepresentation N α ι P hP1 hPmul).comp (normalInclusion N α) = ρ :=
  MonoidHom.ext (upperRepresentation_normal N α ι P hP1 hPmul ρ hPN)

variable (φ : K →+* ℂ)

def complexRepresentation : Representation ℂ (Extension N α) (Fin r → ℂ) :=
  coordinateScalarExtension φ (upperRepresentation N α ι P hP1 hPmul)

theorem complexRepresentation_normal_comp (ρ : Representation K N (Fin r → K))
    (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n) :
    (complexRepresentation N α ι P hP1 hPmul φ).comp (normalInclusion N α) =
      coordinateScalarExtension φ ρ := by
  rw [complexRepresentation, ← coordinateScalarExtension_domain_comp,
    upperRepresentation_normal_comp N α ι P hP1 hPmul ρ hPN]

theorem complexRepresentation_normal (ρ : Representation K N (Fin r → K))
    (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n) (n : N) :
    complexRepresentation N α ι P hP1 hPmul φ (normalInclusion N α n) =
      coordinateScalarExtension φ ρ n :=
  DFunLike.congr_fun (complexRepresentation_normal_comp N α ι P hP1 hPmul φ ρ hPN) n

include φ in
theorem complexRepresentation_normal_irreducible
    (ρ : Representation K N (Fin r → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n) :
    Representation.IsIrreducible
      ((complexRepresentation N α ι P hP1 hPmul φ).comp (normal N α).subtype) := by
  have he : ((complexRepresentation N α ι P hP1 hPmul φ).comp (normal N α).subtype).comp
      (normalEquiv N α).toMonoidHom = coordinateScalarExtension φ ρ :=
    complexRepresentation_normal_comp N α ι P hP1 hPmul φ ρ hPN
  haveI : Representation.IsIrreducible
      (((complexRepresentation N α ι P hP1 hPmul φ).comp (normal N α).subtype).comp
        (normalEquiv N α).toMonoidHom) := by rw [he]; infer_instance
  exact WreathTensor.irreducible_of_comp _ (normalEquiv N α).toMonoidHom

include φ in
theorem complexRepresentation_irreducible
    (ρ : Representation K N (Fin r → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
    (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n) :
    Representation.IsIrreducible (complexRepresentation N α ι P hP1 hPmul φ) := by
  haveI := complexRepresentation_normal_irreducible N α ι P hP1 hPmul φ ρ hPN
  exact WreathTensor.irreducible_of_comp _ (normal N α).subtype

theorem complexRepresentation_of_scalar (x : Extension N α) (e : Kˣ)
    (hscalar : upperUnits N α ι P hP1 hPmul x = scalar e) :
    complexRepresentation N α ι P hP1 hPmul φ x =
      φ (e : K) • (1 : Module.End ℂ (Fin r → ℂ)) := by
  apply LinearMap.toMatrix'.injective
  change LinearMap.toMatrix'
    (coordinateScalarExtension φ (upperRepresentation N α ι P hP1 hPmul) x) = _
  rw [toMatrix_coordinateScalarExtension, upperRepresentation_matrix, hscalar, scalar_coe]
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem complexRepresentation_central (z : Z) :
    complexRepresentation N α ι P hP1 hPmul φ (centralInclusion N α z) =
      φ (ι z : K) • (1 : Module.End ℂ (Fin r → ℂ)) :=
  complexRepresentation_of_scalar N α ι P hP1 hPmul φ _ _
    (upperUnits_central N α ι P hP1 hPmul z)

theorem complexRepresentation_section_scalar (g : A) (e : Kˣ)
    (hg : P g = scalar e) :
    complexRepresentation N α ι P hP1 hPmul φ (baseSection N α g) =
      φ (e : K) • (1 : Module.End ℂ (Fin r → ℂ)) := by
  apply complexRepresentation_of_scalar
  change scalar (ι 1) * P g = scalar e
  rw [map_one, map_one, one_mul, hg]

end Feit.MatrixCoverNormalRealizationR2
