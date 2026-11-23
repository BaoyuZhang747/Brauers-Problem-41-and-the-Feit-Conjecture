import Feit.ExternalTensor
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Faithfulness of external tensors over centerless product groups

Restriction to each factor is faithful by cancellation of a fixed nonzero
pure tensor. A kernel element consequently centralizes each factor, so
centerlessness forces it to be the identity. No scalar-kernel assertion
is supplied as an input.
-/

noncomputable section
namespace Feit.ConductorWidth

open scoped TensorProduct commutatorElement

theorem product_hom_injective_of_centerless
    {G H M : Type*} [Group G] [Group H] [Monoid M]
    (f : G × H →* M)
    (hleft : Function.Injective (f.comp (MonoidHom.inl G H)))
    (hright : Function.Injective (f.comp (MonoidHom.inr G H)))
    (hG : Subgroup.center G = ⊥) (hH : Subgroup.center H = ⊥) :
    Function.Injective f := by
  apply f.ker_eq_bot_iff.mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  rintro ⟨g, h⟩ hker
  have hc (x : G × H) : ⁅(g, h), x⁆ ∈ f.ker :=
    Subgroup.commutator_le_left f.ker ⊤
      (Subgroup.commutator_mem_commutator hker (Subgroup.mem_top x))
  have hg : g ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hcomm : ⁅g, x⁆ = 1 := by
      apply hleft
      change f (⁅g, x⁆, 1) = f (1 : G × H)
      rw [map_one]
      simpa [commutatorElement_def] using hc (x, 1)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  have hh : h ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hcomm : ⁅h, x⁆ = 1 := by
      apply hright
      change f (1, ⁅h, x⁆) = f (1 : G × H)
      rw [map_one]
      simpa [commutatorElement_def] using hc (1, x)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  rw [hG] at hg
  rw [hH] at hh
  exact Prod.ext hg hh

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem tensor_right_cancel {w : W} (hw : w ≠ 0) {v v' : V}
    (h : v ⊗ₜ[ℂ] w = v' ⊗ₜ[ℂ] w) : v = v' := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  have heq := congrArg
    (fun t => TensorProduct.rid ℂ V (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) φ t)) h
  simpa [hφ] using heq

theorem tensor_left_cancel {v : V} (hv : v ≠ 0) {w w' : W}
    (h : v ⊗ₜ[ℂ] w = v ⊗ₜ[ℂ] w') : w = w' := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  have heq := congrArg
    (fun t => TensorProduct.lid ℂ W (TensorProduct.map φ (LinearMap.id : W →ₗ[ℂ] W) t)) h
  simpa [hφ] using heq

theorem externalTensor_injective_of_centerless
    {G H : Type*} [Group G] [Group H] [Nontrivial V] [Nontrivial W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (hρ : Function.Injective ρ) (hσ : Function.Injective σ)
    (hG : Subgroup.center G = ⊥) (hH : Subgroup.center H = ⊥) :
    Function.Injective (Feit.externalTensor ρ σ) := by
  apply product_hom_injective_of_centerless (Feit.externalTensor ρ σ) ?_ ?_ hG hH
  · intro g g' h
    apply hρ
    apply LinearMap.ext
    intro v
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    apply tensor_right_cancel hw
    have heq := congrArg (fun T : Module.End ℂ (V ⊗[ℂ] W) => T (v ⊗ₜ[ℂ] w)) h
    simpa only [MonoidHom.comp_apply, MonoidHom.inl_apply, Feit.externalTensor_tmul,
      map_one, Module.End.one_apply] using heq
  · intro h h' heq
    apply hσ
    apply LinearMap.ext
    intro w
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply tensor_left_cancel hv
    have heq' := congrArg (fun T : Module.End ℂ (V ⊗[ℂ] W) => T (v ⊗ₜ[ℂ] w)) heq
    simpa only [MonoidHom.comp_apply, MonoidHom.inr_apply, Feit.externalTensor_tmul,
      map_one, Module.End.one_apply] using heq'

end Feit.ConductorWidth
