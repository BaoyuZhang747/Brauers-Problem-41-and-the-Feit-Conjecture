import Feit.PowerKernelSimilarityR3
import Feit.JordanKernelMultiplicityR3

/-! A Jordan model means an actual linear change of basis intertwining the
operator with the literal direct sum of truncated strings. Its positive block
multiplicities are unique. No existence/classification theorem is assumed. -/

noncomputable section
namespace Feit.ActualJordanModelUniquenessR3
open CenteredJordanSumR2 CenteredJordanPowerKernelR3 JordanKernelMultiplicityR3
open PowerKernelSimilarityR3

variable (K : Type*) [Field K]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem mulVecLin_pow (A : Matrix I I K) (k : ℕ) :
    (A ^ k).mulVecLin = A.mulVecLin ^ k := by
  induction k with
  | zero => exact Matrix.mulVecLin_one
  | succ k ih =>
    rw [pow_succ, Matrix.mulVecLin_mul, ih, pow_succ]
    rfl

variable {V : Type*} [AddCommGroup V] [Module K V]
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Actual Jordan-string basis data: a genuine linear equivalence and its
entrywise intertwining equation, with no character or multiplicity input. -/
def HasStringModel (f : Module.End K V) (lengths : S → ℕ) : Prop :=
  ∃ e : V ≃ₗ[K] (Index lengths → K),
    ∀ v, e (f v) = (shiftOperator lengths K).mulVecLin (e v)

theorem actual_shift_model (lengths : S → ℕ) :
    HasStringModel K (shiftOperator lengths K).mulVecLin lengths :=
  ⟨LinearEquiv.refl K _, fun _ => rfl⟩

theorem model_power_kernel_dimension (f : Module.End K V) (lengths : S → ℕ)
    (h : HasStringModel K f lengths) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ k)) = ∑ s, min (lengths s) k := by
  obtain ⟨e, he⟩ := h
  rw [finrank_power_ker_eq e f (shiftOperator lengths K).mulVecLin he k,
    ← mulVecLin_pow K]
  exact CenteredJordanPowerKernelR3.finrank_power_ker K lengths k

theorem model_preserved_by_similarity {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K V) (g : Module.End K W) (e : V ≃ₗ[K] W)
    (he : ∀ v, e (f v) = g (e v)) (lengths : S → ℕ)
    (h : HasStringModel K f lengths) : HasStringModel K g lengths := by
  obtain ⟨b, hb⟩ := h
  refine ⟨e.symm.trans b, fun w => ?_⟩
  have hi : e.symm (g w) = f (e.symm w) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  change b (e.symm (g w)) = _
  rw [hi, hb]
  rfl

theorem model_positive_multiplicity_unique {T : Type*} [Fintype T] [DecidableEq T]
    (f : Module.End K V) (lengths : S → ℕ) (lengths' : T → ℕ)
    (h : HasStringModel K f lengths) (h' : HasStringModel K f lengths')
    (d : ℕ) (hd : 0 < d) : multiplicity lengths d = multiplicity lengths' d := by
  apply multiplicity_eq_of_kernel_dimensions K lengths lengths' _ d hd
  intro k
  rw [CenteredJordanPowerKernelR3.finrank_power_ker,
    CenteredJordanPowerKernelR3.finrank_power_ker,
    ← model_power_kernel_dimension K f lengths h k,
    ← model_power_kernel_dimension K f lengths' h' k]

end Feit.ActualJordanModelUniquenessR3
