import Feit.ConductorWidthSplitNorm
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! Completeness follows from literal split maps and the sum of dimensions.
Every actual constituent of the ambient representation occurs in one summand.
This remains valid when distinct ambient summands become equal on restriction. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthSplitComplete
open Representation

variable {G : Type} {I V : Type*} [Group G] [Finite G] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)]
  (ρ : Representation ℂ G V) (σ : ∀ i, Representation ℂ G (W i))
  (inc : ∀ i, IntertwiningMap (σ i) ρ) (proj : ∀ i, IntertwiningMap ρ (σ i))
  (hself : ∀ i (v : W i), proj i (inc i v) = v)
  (horth : ∀ i j, i ≠ j → ∀ v : W j, proj i (inc j v) = 0)

def sumInclusion : (∀ i, W i) →ₗ[ℂ] V where
  toFun v := ∑ i, inc i (v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

include hself horth

theorem projection_sumInclusion (v : ∀ i, W i) (i : I) :
    proj i (sumInclusion ρ σ inc v) = v i := by
  change proj i (∑ j, inc j (v j)) = v i
  rw [map_sum, Finset.sum_eq_single i]
  · exact hself i (v i)
  · intro j _ hji
    exact horth i j hji.symm (v j)
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem sumInclusion_injective : Function.Injective (sumInclusion ρ σ inc) := by
  intro v w he
  funext i
  have h := congrArg (fun x => proj i x) he
  simpa only [projection_sumInclusion ρ σ inc proj hself horth] using h

variable (hdim : (∑ i, Module.finrank ℂ (W i)) = Module.finrank ℂ V)
include hdim

theorem sumInclusion_surjective : Function.Surjective (sumInclusion ρ σ inc) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (sumInclusion_injective ρ σ inc proj hself horth)
  simpa only [Module.finrank_pi_fintype] using hdim

theorem sum_projection (v : V) : (∑ i, inc i (proj i v)) = v := by
  obtain ⟨w, rfl⟩ := sumInclusion_surjective ρ σ inc proj hself horth hdim v
  simp only [projection_sumInclusion ρ σ inc proj hself horth]
  rfl

theorem eq_zero_of_projections (v : V) (hv : ∀ i, proj i v = 0) : v = 0 := by
  rw [← sum_projection ρ σ inc proj hself horth hdim v]
  simp only [hv, map_zero, Finset.sum_const_zero]

theorem occurs_in_component (χ : OrdinaryIrreducibleCharacter G)
    (hχ : characterInnerProduct χ.character ρ.character ≠ 0) :
    ∃ i, characterInnerProduct χ.character (σ i).character ≠ 0 := by
  obtain ⟨f, hf⟩ := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    χ.representation ρ).mp hχ
  by_contra! hn
  apply hf
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change f v = 0
  apply eq_zero_of_projections ρ σ inc proj hself horth hdim (f v)
  intro i
  have hz : (proj i).comp f = 0 := by
    by_contra hne
    exact (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      χ.representation (σ i)).mpr ⟨(proj i).comp f, hne⟩ (hn i)
  exact congrArg (fun a : IntertwiningMap χ.representation (σ i) => a v) hz

theorem character_eq_component (θ : I → OrdinaryIrreducibleCharacter G)
    (hθ : ∀ i, (θ i).character = (σ i).character)
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : characterInnerProduct χ.character ρ.character ≠ 0) :
    ∃ i, χ.character = (θ i).character := by
  obtain ⟨i, hi⟩ := occurs_in_component ρ σ inc proj hself horth hdim χ hχ
  refine ⟨i, ?_⟩
  rw [← hθ i] at hi
  have hp := OrdinaryFiniteCharacterExpansionR6.irreducible_pairing
    (Irr.ofOrdinary χ) (Irr.ofOrdinary (θ i))
  change characterInnerProduct χ.character (θ i).character = _ at hp
  have he : Irr.ofOrdinary (θ i) = Irr.ofOrdinary χ := by
    by_contra hn
    rw [if_neg hn] at hp
    exact hi hp
  exact ((Irr.ofOrdinary_eq_iff _ _).mp he).symm

end Feit.ConductorWidthSplitComplete
