import Feit.PositiveStringPartitionR3
import Feit.NilpotentJordanBasisInputR3

/-! Canonical partition data for actual nilpotent operators, conditional on
the transparent universal Jordan-basis existence input. Positive strings are
sorted and their actual coordinate intertwiner is constructed before unique
partition extraction. The partition, model, size, kernel profile and similarity
invariance are derived conclusions, not fields of the published input. -/

noncomputable section
universe u v
namespace Feit.NilpotentPartitionR3
open ActualPartitionModelR3 NilpotentJordanBasisInputR3

variable (hJordan : NilpotentJordanBasisInput.{u, v})
    (K : Type u) [Field K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

include hJordan

theorem exists_partition_model (f : Module.End K V) (hnil : IsNilpotent f) :
    ∃ μ, HasPartitionModel K f μ := by
  obtain ⟨r, lengths, hpos, hmodel⟩ := hJordan K V f hnil
  exact ⟨PositiveStringPartitionR3.diagram lengths,
    PositiveStringPartitionR3.hasPartitionModel lengths hpos K f hmodel⟩

def partition (f : Module.End K V) (hnil : IsNilpotent f) : YoungDiagram :=
  partitionOfModel K f (exists_partition_model hJordan K f hnil)

theorem partition_spec (f : Module.End K V) (hnil : IsNilpotent f) :
    HasPartitionModel K f (partition hJordan K f hnil) :=
  partitionOfModel_spec K f (exists_partition_model hJordan K f hnil)

theorem partition_card (f : Module.End K V) (hnil : IsNilpotent f) :
    (partition hJordan K f hnil).card = Module.finrank K V :=
  model_card K f _ (partition_spec hJordan K f hnil)

def partitionOfDimension (f : Module.End K V) (hnil : IsNilpotent f) :
    PartitionJordanStringsR3.PartitionOf (Module.finrank K V) :=
  ⟨partition hJordan K f hnil, partition_card hJordan K f hnil⟩

theorem partition_eq_of_model (f : Module.End K V) (hnil : IsNilpotent f)
    (μ : YoungDiagram) (hμ : HasPartitionModel K f μ) : partition hJordan K f hnil = μ :=
  model_unique K f _ μ (partition_spec hJordan K f hnil) hμ

theorem partition_independent (hJordan' : NilpotentJordanBasisInput.{u, v})
    (f : Module.End K V) (hnil hnil' : IsNilpotent f) :
    partition hJordan K f hnil = partition hJordan' K f hnil' :=
  partition_eq_of_model hJordan K f hnil _ (partition_spec hJordan' K f hnil')

theorem partition_kernel_increment (f : Module.End K V) (hnil : IsNilpotent f) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ (k + 1))) =
      Module.finrank K (LinearMap.ker (f ^ k)) + (partition hJordan K f hnil).colLen k :=
  model_kernel_increment K f _ (partition_spec hJordan K f hnil) k

theorem partition_kernel_dimension (f : Module.End K V) (hnil : IsNilpotent f) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ k)) =
      ∑ i, min (PartitionJordanStringsR3.lengths (partition hJordan K f hnil) i) k :=
  model_power_kernel_dimension K f _ (partition_spec hJordan K f hnil) k

theorem partition_colLen (f : Module.End K V) (hnil : IsNilpotent f) (k : ℕ) :
    (partition hJordan K f hnil).colLen k =
      Module.finrank K (LinearMap.ker (f ^ (k + 1))) - Module.finrank K (LinearMap.ker (f ^ k)) := by
  rw [partition_kernel_increment hJordan K f hnil k, Nat.add_sub_cancel_left]

variable {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem partition_eq_of_kernel_dimensions (f : Module.End K V) (g : Module.End K W)
    (hf : IsNilpotent f) (hg : IsNilpotent g)
    (hker : ∀ k, Module.finrank K (LinearMap.ker (f ^ k)) =
      Module.finrank K (LinearMap.ker (g ^ k))) :
    partition hJordan K f hf = partition hJordan K g hg :=
  model_unique_of_kernel_dimensions K f g _ _
    (partition_spec hJordan K f hf) (partition_spec hJordan K g hg) hker

theorem partition_similarity (f : Module.End K V) (g : Module.End K W)
    (e : V ≃ₗ[K] W) (he : ∀ v, e (f v) = g (e v))
    (hf : IsNilpotent f) (hg : IsNilpotent g) :
    partition hJordan K f hf = partition hJordan K g hg :=
  model_unique K g _ _
    (model_preserved_by_similarity K f g e he _ (partition_spec hJordan K f hf))
    (partition_spec hJordan K g hg)

theorem exists_similarity_of_partition_eq (f : Module.End K V) (g : Module.End K W)
    (hf : IsNilpotent f) (hg : IsNilpotent g)
    (heq : partition hJordan K f hf = partition hJordan K g hg) :
    ∃ e : V ≃ₗ[K] W, ∀ v, e (f v) = g (e v) := by
  have hmuf := partition_spec hJordan K f hf
  have hmug := partition_spec hJordan K g hg
  rw [← heq] at hmug
  obtain ⟨bf, hbf⟩ := hmuf
  obtain ⟨bg, hbg⟩ := hmug
  refine ⟨bf.trans bg.symm, ?_⟩
  intro v
  apply bg.injective
  change bg (bg.symm (bf (f v))) = bg (g (bg.symm (bf v)))
  rw [bg.apply_symm_apply, hbg, bg.apply_symm_apply, hbf]

theorem partition_eq_iff_exists_similarity (f : Module.End K V) (g : Module.End K W)
    (hf : IsNilpotent f) (hg : IsNilpotent g) :
    partition hJordan K f hf = partition hJordan K g hg ↔
      ∃ e : V ≃ₗ[K] W, ∀ v, e (f v) = g (e v) := by
  constructor
  · exact exists_similarity_of_partition_eq hJordan K f g hf hg
  · rintro ⟨e, he⟩
    exact partition_similarity hJordan K f g e he hf hg

theorem partition_eq_iff_kernel_dimensions (f : Module.End K V) (g : Module.End K W)
    (hf : IsNilpotent f) (hg : IsNilpotent g) :
    partition hJordan K f hf = partition hJordan K g hg ↔
      ∀ k, Module.finrank K (LinearMap.ker (f ^ k)) =
        Module.finrank K (LinearMap.ker (g ^ k)) := by
  constructor
  · intro heq k
    rw [partition_kernel_dimension hJordan K f hf, partition_kernel_dimension hJordan K g hg, heq]
  · exact partition_eq_of_kernel_dimensions hJordan K f g hf hg

omit hJordan [FiniteDimensional K V] [FiniteDimensional K W] in
theorem nilpotent_conj (f : Module.End K V) (e : V ≃ₗ[K] W) (hf : IsNilpotent f) :
    IsNilpotent (e.conj f) :=
  hf.map e.conjRingEquiv.toRingHom

theorem partition_conj (f : Module.End K V) (e : V ≃ₗ[K] W) (hf : IsNilpotent f) :
    partition hJordan K (e.conj f) (nilpotent_conj K f e hf) = partition hJordan K f hf :=
  (partition_similarity hJordan K f (e.conj f) e (by intro v; simp) hf
    (nilpotent_conj K f e hf)).symm

end Feit.NilpotentPartitionR3
