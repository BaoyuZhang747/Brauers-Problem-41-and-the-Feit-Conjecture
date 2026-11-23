import Feit.PartitionJordanKernelR3
import Feit.ActualJordanModelUniquenessR3

/-! A partition model is an actual linear equivalence with the row-string
operator. Kernel increments prove uniqueness of the Young diagram. A canonical
partition can then be extracted from an explicit model-existence witness;
the result is independent of that witness and invariant under similarity.
This file supplies no general Jordan-basis existence/classification input. -/

noncomputable section
namespace Feit.ActualPartitionModelR3
open PartitionJordanStringsR3 CenteredJordanSumR2
open scoped BigOperators

variable (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]

/-- Genuine row-string coordinates and their intertwining equation. -/
def HasPartitionModel (f : Module.End K V) (μ : YoungDiagram) : Prop :=
  ActualJordanModelUniquenessR3.HasStringModel K f (lengths μ)

theorem actual_row_model (μ : YoungDiagram) :
    HasPartitionModel K (shiftOperator (lengths μ) K).mulVecLin μ :=
  ActualJordanModelUniquenessR3.actual_shift_model K (lengths μ)

theorem model_card (f : Module.End K V) (μ : YoungDiagram) (h : HasPartitionModel K f μ) :
    μ.card = Module.finrank K V := by
  obtain ⟨e, _⟩ := h
  simpa only [Module.finrank_pi, card_index] using e.finrank_eq.symm

theorem model_power_kernel_dimension (f : Module.End K V) (μ : YoungDiagram)
    (h : HasPartitionModel K f μ) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ k)) = ∑ i, min (lengths μ i) k :=
  ActualJordanModelUniquenessR3.model_power_kernel_dimension K f (lengths μ) h k

theorem model_kernel_increment (f : Module.End K V) (μ : YoungDiagram)
    (h : HasPartitionModel K f μ) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ (k + 1))) =
      Module.finrank K (LinearMap.ker (f ^ k)) + μ.colLen k := by
  rw [model_power_kernel_dimension K f μ h, model_power_kernel_dimension K f μ h]
  have hs := CenteredJordanPowerKernelR3.power_kernel_increment K (lengths μ) k
  simpa only [CenteredJordanPowerKernelR3.finrank_power_ker,
    PartitionJordanKernelR3.column_count] using hs

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Equality of actual kernel profiles identifies the actual diagrams, even
when the two operators act on different vector spaces. -/
theorem model_unique_of_kernel_dimensions (f : Module.End K V) (g : Module.End K W)
    (μ ν : YoungDiagram) (hμ : HasPartitionModel K f μ) (hν : HasPartitionModel K g ν)
    (hker : ∀ k, Module.finrank K (LinearMap.ker (f ^ k)) =
      Module.finrank K (LinearMap.ker (g ^ k))) : μ = ν := by
  have hc (k : ℕ) : μ.colLen k = ν.colLen k := by
    have h1 := model_kernel_increment K f μ hμ k
    have h2 := model_kernel_increment K g ν hν k
    rw [hker (k + 1), hker k] at h1
    exact Nat.add_left_cancel (h1.symm.trans h2)
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hc j]

theorem model_unique (f : Module.End K V) (μ ν : YoungDiagram)
    (hμ : HasPartitionModel K f μ) (hν : HasPartitionModel K f ν) : μ = ν :=
  model_unique_of_kernel_dimensions K f f μ ν hμ hν (fun _ => rfl)

theorem model_preserved_by_similarity (f : Module.End K V) (g : Module.End K W)
    (e : V ≃ₗ[K] W) (he : ∀ v, e (f v) = g (e v))
    (μ : YoungDiagram) (hμ : HasPartitionModel K f μ) : HasPartitionModel K g μ :=
  ActualJordanModelUniquenessR3.model_preserved_by_similarity K f g e he (lengths μ) hμ

theorem exists_model_preserved_by_similarity (f : Module.End K V) (g : Module.End K W)
    (e : V ≃ₗ[K] W) (he : ∀ v, e (f v) = g (e v))
    (h : ∃ μ, HasPartitionModel K f μ) : ∃ μ, HasPartitionModel K g μ := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, model_preserved_by_similarity K f g e he μ hμ⟩

/-- Canonical extraction is defined only after a genuine model exists. -/
def partitionOfModel (f : Module.End K V) (h : ∃ μ, HasPartitionModel K f μ) : YoungDiagram :=
  h.choose

theorem partitionOfModel_spec (f : Module.End K V) (h : ∃ μ, HasPartitionModel K f μ) :
    HasPartitionModel K f (partitionOfModel K f h) := h.choose_spec

theorem partitionOfModel_eq (f : Module.End K V) (h : ∃ μ, HasPartitionModel K f μ)
    (μ : YoungDiagram) (hμ : HasPartitionModel K f μ) : partitionOfModel K f h = μ :=
  model_unique K f _ μ (partitionOfModel_spec K f h) hμ

theorem partitionOfModel_choice_independent (f : Module.End K V)
    (h h' : ∃ μ, HasPartitionModel K f μ) : partitionOfModel K f h = partitionOfModel K f h' :=
  partitionOfModel_eq K f h _ (partitionOfModel_spec K f h')

theorem partitionOfModel_card (f : Module.End K V) (h : ∃ μ, HasPartitionModel K f μ) :
    (partitionOfModel K f h).card = Module.finrank K V :=
  model_card K f _ (partitionOfModel_spec K f h)

def partitionOfDimension (f : Module.End K V) (h : ∃ μ, HasPartitionModel K f μ) :
    PartitionOf (Module.finrank K V) :=
  ⟨partitionOfModel K f h, partitionOfModel_card K f h⟩

theorem partitionOfModel_similarity (f : Module.End K V) (g : Module.End K W)
    (e : V ≃ₗ[K] W) (he : ∀ v, e (f v) = g (e v))
    (hf : ∃ μ, HasPartitionModel K f μ) (hg : ∃ μ, HasPartitionModel K g μ) :
    partitionOfModel K f hf = partitionOfModel K g hg :=
  model_unique K g _ _
    (model_preserved_by_similarity K f g e he _ (partitionOfModel_spec K f hf))
    (partitionOfModel_spec K g hg)

theorem exists_model_conj (f : Module.End K V) (e : V ≃ₗ[K] W)
    (h : ∃ μ, HasPartitionModel K f μ) : ∃ μ, HasPartitionModel K (e.conj f) μ :=
  exists_model_preserved_by_similarity K f (e.conj f) e (by intro v; simp) h

theorem partitionOfModel_conj (f : Module.End K V) (e : V ≃ₗ[K] W)
    (h : ∃ μ, HasPartitionModel K f μ) :
    partitionOfModel K (e.conj f) (exists_model_conj K f e h) = partitionOfModel K f h :=
  (partitionOfModel_similarity K f (e.conj f) e (by intro v; simp) h
    (exists_model_conj K f e h)).symm

end Feit.ActualPartitionModelR3
