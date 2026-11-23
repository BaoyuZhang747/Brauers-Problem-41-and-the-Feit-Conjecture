import Feit.InvariantCyclotomicCommonSystemsR2
import Feit.CoefficientProjectiveComparisonR2

/-! Individual returns and full-centralizer scalars for the two fixed
associated systems. Normal character fields imply the coefficient fixedness;
absolute irreducibility supplies the scalar values in the same coefficient
field. Neither a return nor a scalar function is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.InvariantCyclotomicSystemReturnsR2

open ProjectiveMatrixDuality InvariantCyclotomicCommonSystemsR2

variable {A B V W : Type} [Group A] [Finite A] [Group B] [Finite B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (N : Subgroup A) [N.Normal] (M : Subgroup B) [M.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
  (τ : Representation ℂ M W) [Representation.IsIrreducible τ]
  (hinv : ∀ a : A, ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n)
  (hinv₀ : ∀ b : B, ∀ m : M, τ.character (conjugationAction M b m) = τ.character m)
  (e : B ⧸ M ≃* A ⧸ N)
  (hA : BrauerRealisationInput (UpperCover N M ρ τ hinv hinv₀ e))
  (hB : BrauerRealisationInput (LowerCover N M ρ τ hinv hinv₀ e))

local instance : Nonempty (Fin (Module.finrank ℂ V)) := ⟨⟨0, Module.finrank_pos⟩⟩
local instance : Nonempty (Fin (Module.finrank ℂ W)) := ⟨⟨0, Module.finrank_pos⟩⟩

local notation "X" => upper N M ρ τ hinv hinv₀ e hA
local notation "Y" => lower N M ρ τ hinv hinv₀ e hB
local notation "R" => upperNormal N M ρ τ hinv hinv₀ e hA
local notation "S₀" => lowerNormal N M ρ τ hinv hinv₀ e hB

theorem upper_conjugation (a : A) (n : N) :
    MulAut.conj (X a) (representationMatrixOver R n) =
      representationMatrixOver R (conjugationAction N a n) := by
  simp only [MulAut.conj_apply]
  rw [upper_covariance, mul_assoc, mul_inv_cancel, mul_one]

theorem lower_conjugation (b : B) (m : M) :
    MulAut.conj (Y b) (representationMatrixOver S₀ m) =
      representationMatrixOver S₀ (conjugationAction M b m) := by
  simp only [MulAut.conj_apply]
  rw [lower_covariance, mul_assoc, mul_inv_cancel, mul_one]

theorem upper_return (F : IntermediateField ℚ ℂ)
    (hρ : characterField ρ.character ≤ F)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure F σ) :
    ∃ u : A ⧸ N → cyclotomicClosureˣ,
      ∃ S : (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) cyclotomicClosure)ˣ,
        u 1 = 1 ∧ ∀ a, coefficient σ.toRingEquiv (X a) =
          scalar (u (QuotientGroup.mk' N a)) * MulAut.conj S (X a) := by
  let := upper_absolutely_irreducible N M ρ τ hinv hinv₀ e hA
  apply exists_coefficient_return_over N cyclotomicClosure.subtype R X
    (upper_one N M ρ τ hinv hinv₀ e hA)
    (upper_normal_mul N M ρ τ hinv hinv₀ e hA)
    (upper_conjugation N M ρ τ hinv hinv₀ e hA) σ.toRingEquiv
  intro n
  apply hσ
  rw [upper_normal_character]
  exact hρ (mem_characterField ρ.character n)

/-- The lower return is indexed by the same original quotient as the upper
return; transport uses the fixed quotient equivalence, not a new factor. -/
theorem lower_return (F : IntermediateField ℚ ℂ)
    (hτ : characterField τ.character ≤ F)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure F σ) :
    ∃ v : A ⧸ N → cyclotomicClosureˣ,
      ∃ T : (Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) cyclotomicClosure)ˣ,
        v 1 = 1 ∧ ∀ b, coefficient σ.toRingEquiv (Y b) =
          scalar (v (e (QuotientGroup.mk' M b))) * MulAut.conj T (Y b) := by
  let := lower_absolutely_irreducible N M ρ τ hinv hinv₀ e hB
  have hfix (m : M) : σ.toRingEquiv (Representation.character S₀ m) =
      Representation.character S₀ m := by
    apply hσ
    rw [lower_normal_character]
    exact hτ (mem_characterField τ.character m)
  obtain ⟨v, T, hv, hT⟩ := exists_coefficient_return_over M cyclotomicClosure.subtype S₀ Y
    (lower_one N M ρ τ hinv hinv₀ e hB)
    (lower_normal_mul N M ρ τ hinv hinv₀ e hB)
    (lower_conjugation N M ρ τ hinv hinv₀ e hB) σ.toRingEquiv hfix
  refine ⟨fun q => v (e.symm q), T, ?_, ?_⟩
  · simpa only [map_one] using hv
  · intro b
    simpa only [MulEquiv.symm_apply_apply] using hT b

/-- Both normalized individual returns are constructed after the upper and
lower coefficient models have already been fixed. -/
theorem paired_returns (F : IntermediateField ℚ ℂ)
    (hρ : characterField ρ.character ≤ F) (hτ : characterField τ.character ≤ F)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure F σ) :
    ∃ u v : A ⧸ N → cyclotomicClosureˣ,
      ∃ S : (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) cyclotomicClosure)ˣ,
      ∃ T : (Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) cyclotomicClosure)ˣ,
        u 1 = 1 ∧ v 1 = 1 ∧
        (∀ a, coefficient σ.toRingEquiv (X a) =
          scalar (u (QuotientGroup.mk' N a)) * MulAut.conj S (X a)) ∧
        (∀ b, coefficient σ.toRingEquiv (Y b) =
          scalar (v (e (QuotientGroup.mk' M b))) * MulAut.conj T (Y b)) := by
  obtain ⟨u, S, hu, hS⟩ := upper_return N M ρ τ hinv hinv₀ e hA F hρ σ hσ
  obtain ⟨v, T, hv, hT⟩ := lower_return N M ρ τ hinv hinv₀ e hB F hτ σ hσ
  exact ⟨u, v, S, T, hu, hv, hS, hT⟩

theorem upper_central_scalar_exists (z : Subgroup.centralizer (N : Set A)) :
    ∃ c : cyclotomicClosureˣ, X z.val = scalar c := by
  let := upper_absolutely_irreducible N M ρ τ hinv hinv₀ e hA
  have hz : conjugationAction N z.val = 1 := by
    change z.val ∈ (conjugationAction N).ker
    rw [conjugationAction_ker]
    exact z.property
  obtain ⟨c, hc⟩ := exists_scalar_over_of_conjugations_eq cyclotomicClosure.subtype R (X z.val) 1
    (fun n => by rw [upper_conjugation, hz]; simp only [MulAut.one_apply, map_one])
  exact ⟨c, by simpa only [mul_one] using hc⟩

theorem lower_central_scalar_exists (z : Subgroup.centralizer (M : Set B)) :
    ∃ c : cyclotomicClosureˣ, Y z.val = scalar c := by
  let := lower_absolutely_irreducible N M ρ τ hinv hinv₀ e hB
  have hz : conjugationAction M z.val = 1 := by
    change z.val ∈ (conjugationAction M).ker
    rw [conjugationAction_ker]
    exact z.property
  obtain ⟨c, hc⟩ := exists_scalar_over_of_conjugations_eq cyclotomicClosure.subtype S₀ (Y z.val) 1
    (fun m => by rw [lower_conjugation, hz]; simp only [MulAut.one_apply, map_one])
  exact ⟨c, by simpa only [mul_one] using hc⟩

def upperCentralScalar (z : Subgroup.centralizer (N : Set A)) : cyclotomicClosureˣ :=
  (upper_central_scalar_exists N M ρ τ hinv hinv₀ e hA z).choose

def lowerCentralScalar (z : Subgroup.centralizer (M : Set B)) : cyclotomicClosureˣ :=
  (lower_central_scalar_exists N M ρ τ hinv hinv₀ e hB z).choose

theorem upperCentralScalar_spec (z : Subgroup.centralizer (N : Set A)) :
    X z.val = scalar (upperCentralScalar N M ρ τ hinv hinv₀ e hA z) :=
  (upper_central_scalar_exists N M ρ τ hinv hinv₀ e hA z).choose_spec

theorem lowerCentralScalar_spec (z : Subgroup.centralizer (M : Set B)) :
    Y z.val = scalar (lowerCentralScalar N M ρ τ hinv hinv₀ e hB z) :=
  (lower_central_scalar_exists N M ρ τ hinv hinv₀ e hB z).choose_spec

@[simp] theorem upperCentralScalar_one : upperCentralScalar N M ρ τ hinv hinv₀ e hA 1 = 1 := by
  apply scalar_injective (ι := Fin (Module.finrank ℂ V))
  rw [← upperCentralScalar_spec]
  simp only [OneMemClass.coe_one, upper_one, map_one]

@[simp] theorem lowerCentralScalar_one : lowerCentralScalar N M ρ τ hinv hinv₀ e hB 1 = 1 := by
  apply scalar_injective (ι := Fin (Module.finrank ℂ W))
  rw [← lowerCentralScalar_spec]
  simp only [OneMemClass.coe_one, lower_one, map_one]

end Feit.InvariantCyclotomicSystemReturnsR2

namespace Feit

variable {A : Type*} [Group A] (N H : Subgroup A)

/-- A full ambient centralizer contained in the lower group centralizes its
actual normal intersection. This is the literal map used by lower scalars. -/
def centralizerToSubgroupOf (hC : Subgroup.centralizer (N : Set A) ≤ H) :
    Subgroup.centralizer (N : Set A) →*
      Subgroup.centralizer (N.subgroupOf H : Set H) :=
  (Subgroup.inclusion hC).codRestrict _ (fun z => by
    intro m hm
    apply Subtype.ext
    exact z.property m.val hm)

@[simp] theorem centralizerToSubgroupOf_coe
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (z : Subgroup.centralizer (N : Set A)) :
    (((centralizerToSubgroupOf N H hC z).val : H) : A) = z.val := rfl

end Feit
