import Feit.InvariantLowerCoefficientOperatorsR13
import Feit.CoefficientMatrixSchurR2

/-! The full original centralizer has one actual coefficient-field scalar
on the SAME lower model. Schur descent constructs it in that field; both
the projective matrix and its linear operator have this very same value. -/
noncomputable section
namespace Feit.InvariantLowerCoefficientScalarR13
open ProjectiveMatrixDuality InvariantLowerFiniteCoverR13
  InvariantLowerCyclotomicModelR13 InvariantLowerCoefficientOperatorsR13

section General
variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (Feit.conjugationAction L h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover L τ hinv))

local notation "K" => cyclotomicClosure
local notation "I" => Fin (Module.finrank ℂ V)
local notation "W" => I → K

theorem exists_scalar_of_conjugation_fixed (h : H)
    (hcentral : ∀ l : L, Feit.conjugationAction L h l = l) :
    ∃ c : Kˣ, projective L τ hinv hB h = scalar c ∧
      (operator L τ hinv hB h : Module.End K W) = (c : K) • 1 := by
  letI : Nonempty I := ⟨⟨0, Module.finrank_pos⟩⟩
  letI := normal_absolutely_irreducible L τ hinv hB
  obtain ⟨c, hc⟩ := exists_scalar_over_of_conjugations_eq
    cyclotomicClosure.subtype (normal L τ hinv hB)
    (projective L τ hinv hB h) 1 (fun l => by
      simp only [MulAut.conj_apply, one_mul, inv_one, mul_one]
      rw [projective_covariance L τ hinv hB h l, hcentral l,
        mul_assoc, mul_inv_cancel, mul_one])
  have hc' : projective L τ hinv hB h = scalar c := by
    simpa only [mul_one] using hc
  refine ⟨c, hc', ?_⟩
  apply LinearMap.toMatrixAlgEquiv'.injective
  simpa only [map_smul, map_one, operator_matrix, scalar_coe] using
    congrArg (fun A : (Matrix I I K)ˣ => A.val) hc'
end General

section Original
variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (Feit.conjugationAction (N.subgroupOf H) h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover (N.subgroupOf H) τ hinv))
  (hC : Subgroup.centralizer (N : Set A) ≤ H)

local notation "K" => cyclotomicClosure
local notation "W" => Fin (Module.finrank ℂ V) → K

theorem exists_centralizer_scalar (c : Subgroup.centralizer (N : Set A)) :
    ∃ z : Kˣ, projective (N.subgroupOf H) τ hinv hB ⟨(c : A), hC c.property⟩ =
      scalar z ∧
      (operator (N.subgroupOf H) τ hinv hB ⟨(c : A), hC c.property⟩ :
        Module.End K W) = (z : K) • 1 := by
  apply exists_scalar_of_conjugation_fixed (N.subgroupOf H) τ hinv hB
  intro l
  apply Subtype.ext
  apply Subtype.ext
  change (c : A) * ((l : H) : A) * (c : A)⁻¹ = ((l : H) : A)
  rw [← c.property ((l : H) : A) l.property, mul_assoc, mul_inv_cancel, mul_one]

def centralizerScalar (c : Subgroup.centralizer (N : Set A)) : Kˣ :=
  (exists_centralizer_scalar N H τ hinv hB hC c).choose

theorem centralizerScalar_projective (c : Subgroup.centralizer (N : Set A)) :
    projective (N.subgroupOf H) τ hinv hB ⟨(c : A), hC c.property⟩ =
      scalar (centralizerScalar N H τ hinv hB hC c) :=
  (exists_centralizer_scalar N H τ hinv hB hC c).choose_spec.1

theorem centralizerScalar_operator (c : Subgroup.centralizer (N : Set A)) :
    (operator (N.subgroupOf H) τ hinv hB ⟨(c : A), hC c.property⟩ : Module.End K W) =
      (centralizerScalar N H τ hinv hB hC c : K) • 1 :=
  (exists_centralizer_scalar N H τ hinv hB hC c).choose_spec.2
end Original

end Feit.InvariantLowerCoefficientScalarR13
