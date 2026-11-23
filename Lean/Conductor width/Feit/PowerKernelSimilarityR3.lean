import Feit.CenteredJordanPowerKernelR3

/-! Actual kernel invariants under linear similarity. This does not assert
existence of a Jordan basis or replace it with a free partition label. -/

noncomputable section
namespace Feit.PowerKernelSimilarityR3
open scoped BigOperators

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def kernelEquiv (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ v, e (f v) = g (e v)) : LinearMap.ker f ≃ₗ[K] LinearMap.ker g where
  toFun v := ⟨e v.val, by
    change g (e v.val) = 0
    rw [← h, v.property, map_zero]⟩
  invFun w := ⟨e.symm w.val, by
    change f (e.symm w.val) = 0
    apply e.injective
    rw [h, e.apply_symm_apply, w.property, map_zero]⟩
  left_inv v := by apply Subtype.ext; exact e.symm_apply_apply v.val
  right_inv w := by apply Subtype.ext; exact e.apply_symm_apply w.val
  map_add' v w := by apply Subtype.ext; exact e.map_add v.val w.val
  map_smul' a v := by apply Subtype.ext; exact e.map_smul a v.val

theorem intertwines_power (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ v, e (f v) = g (e v)) (k : ℕ) (v : V) : e ((f ^ k) v) = (g ^ k) (e v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change e ((f ^ k) (f v)) = (g ^ k) (g (e v))
    rw [ih, h]

def powerKernelEquiv (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ v, e (f v) = g (e v)) (k : ℕ) :
    LinearMap.ker (f ^ k) ≃ₗ[K] LinearMap.ker (g ^ k) :=
  kernelEquiv e (f ^ k) (g ^ k) (intertwines_power e f g h k)

theorem finrank_power_ker_eq (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ v, e (f v) = g (e v)) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ k)) = Module.finrank K (LinearMap.ker (g ^ k)) :=
  (powerKernelEquiv e f g h k).finrank_eq

theorem eigenspace_power_ker_eq (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ v, e (f v) = g (e v)) (a : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((f - a • LinearMap.id) ^ k)) =
      Module.finrank K (LinearMap.ker ((g - a • LinearMap.id) ^ k)) := by
  apply finrank_power_ker_eq e
  intro v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, h]

end Feit.PowerKernelSimilarityR3
