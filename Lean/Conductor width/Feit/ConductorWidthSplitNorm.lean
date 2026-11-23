import Feit.ExternalTensor

/-! A genuine split family of nonzero representations is irreducible when
its size saturates the actual endomorphism dimension of the ambient module.
No decomposition or completeness hypothesis is needed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthSplitNorm
open Representation

variable {G I V : Type*} [Group G] [Finite G] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)]
  (ρ : Representation ℂ G V) (σ : ∀ i, Representation ℂ G (W i))
  (inc : ∀ i, IntertwiningMap (σ i) ρ) (proj : ∀ i, IntertwiningMap ρ (σ i))

def assemble : (∀ i, IntertwiningMap (σ i) (σ i)) →ₗ[ℂ] IntertwiningMap ρ ρ where
  toFun f := ∑ i, (inc i).comp ((f i).comp (proj i))
  map_add' f g := by
    simp only [Pi.add_apply, IntertwiningMap.comp_add, IntertwiningMap.add_comp,
      Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, IntertwiningMap.smul_comp, IntertwiningMap.comp_smul,
      Finset.smul_sum, RingHom.id_apply]

variable
  (hself : ∀ i (v : W i), proj i (inc i v) = v)
  (horth : ∀ i j, i ≠ j → ∀ v : W j, proj i (inc j v) = 0)

include hself horth

theorem assemble_project (f : ∀ i, IntertwiningMap (σ i) (σ i)) (i : I) (v : W i) :
    proj i (assemble ρ σ inc proj f (inc i v)) = f i v := by
  change proj i ((∑ j, (inc j).comp ((f j).comp (proj j))) (inc i v)) = f i v
  rw [IntertwiningMap.sum_apply]
  simp only [IntertwiningMap.comp_apply]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [hself, hself]
  · intro j _ hji
    exact horth i j hji.symm _
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem assemble_injective : Function.Injective (assemble ρ σ inc proj) := by
  intro f g h
  funext i
  ext v
  have he := congrArg (fun a : IntertwiningMap ρ ρ => proj i (a (inc i v))) h
  simpa only [assemble_project ρ σ inc proj hself horth,
    IntertwiningMap.toLinearMap_apply] using he

theorem sum_end_finrank_le :
    (∑ i, Module.finrank ℂ (IntertwiningMap (σ i) (σ i))) ≤
      Module.finrank ℂ (IntertwiningMap ρ ρ) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (assemble_injective ρ σ inc proj hself horth)
  rwa [Module.finrank_pi_fintype] at h

theorem irreducible_of_norm_eq_card [∀ i, Nontrivial (W i)]
    (hnorm : characterInnerProduct ρ.character ρ.character = (Fintype.card I : ℂ)) :
    ∀ i, IsIrreducible (σ i) := by
  have hn : Module.finrank ℂ (IntertwiningMap ρ ρ) = Fintype.card I := by
    rw [characterInnerProduct_eq_finrank] at hnorm
    exact_mod_cast hnorm
  have hpos (i : I) : 1 ≤ Module.finrank ℂ (IntertwiningMap (σ i) (σ i)) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨1, ?_⟩
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : W i)
    exact hv (congrArg (fun f : IntertwiningMap (σ i) (σ i) => f v) he)
  have hle := sum_end_finrank_le ρ σ inc proj hself horth
  rw [hn] at hle
  have hge := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpos i)
  have heq : (∑ i : I, (1 : ℕ)) =
      ∑ i, Module.finrank ℂ (IntertwiningMap (σ i) (σ i)) := by
    apply le_antisymm hge
    simpa using hle
  have heach := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hpos i)).mp heq
  intro i
  exact irreducible_of_finrank_intertwining_self_eq_one (σ i)
    (heach i (Finset.mem_univ i)).symm

end Feit.ConductorWidthSplitNorm
