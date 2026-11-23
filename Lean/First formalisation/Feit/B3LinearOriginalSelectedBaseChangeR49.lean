import Feit.B3LinearOriginalWordBaseChangeR49
import Feit.RepresentationRangeBaseChangeR19

/-! The literal selected block inherits the original operator base change.
The range equivalence is the already checked split-idempotent equivalence;
its ambient-vector formula is reused. Thus restriction identities plus an
ambient averaging calculation derive the selected operator conjugation.
No independent selected comparison outcome is supplied. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3LinearOriginalSelectedBaseChangeR49
open Representation RepresentationRangeBaseChangeR19

variable {K G V W : Type*} [Field K] [Algebra K ℂ] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  (rho : Representation K G V) (sigma : Representation ℂ G W)
  (E : Representation.Equiv (IntegralReduction.baseChange (k := ℂ) rho) sigma)
  (p : IntertwiningMap rho rho) (hp : IsIdempotentElem p)
  (q : IntertwiningMap sigma sigma) (hq : IsIdempotentElem q)
  (hshape : E.toLinearEquiv.conj (p.toLinearMap.baseChange ℂ) = q.toLinearMap)

local notation "F" => literalEquiv rho sigma E p hp q hq hshape

theorem original_selected_operator_conjugation
    (T : IntertwiningMap p.range.toRepresentation p.range.toRepresentation)
    (T0 : IntertwiningMap rho rho)
    (U : IntertwiningMap q.range.toRepresentation q.range.toRepresentation)
    (U0 : IntertwiningMap sigma sigma)
    (hT : ∀ x : ↥p.range.toSubmodule, (T x : V) = T0 (x : V))
    (hU : ∀ x : ↥q.range.toSubmodule, (U x : W) = U0 (x : W))
    (hwhole : E.toLinearEquiv.conj (T0.toLinearMap.baseChange ℂ) = U0.toLinearMap) :
    (F).toLinearEquiv.conj (T.toLinearMap.baseChange ℂ) = U.toLinearMap := by
  have hE (z : ℂ ⊗[K] V) :
      E.toLinearEquiv (T0.toLinearMap.baseChange ℂ z) = U0.toLinearMap (E.toLinearEquiv z) := by
    have h := LinearMap.congr_fun hwhole (E.toLinearEquiv z)
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] using h
  have hF (z : ℂ ⊗[K] ↥p.range.toSubmodule) :
      (F).toLinearEquiv (T.toLinearMap.baseChange ℂ z) = U.toLinearMap ((F).toLinearEquiv z) := by
    induction z using TensorProduct.induction_on with
    | zero =>
        have hT0 : T.toLinearMap.baseChange ℂ
            (0 : ℂ ⊗[K] ↥p.range.toSubmodule) = 0 :=
          (T.toLinearMap.baseChange ℂ).map_zero
        have hF0 : (F).toLinearEquiv (0 : ℂ ⊗[K] ↥p.range.toSubmodule) =
            (0 : ↥q.range.toSubmodule) := (F).toLinearEquiv.toLinearMap.map_zero
        have hU0 : U.toLinearMap (0 : ↥q.range.toSubmodule) = 0 := U.toLinearMap.map_zero
        rw [hT0, hF0, hU0]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
        apply Subtype.ext
        change (F (T.toLinearMap.baseChange ℂ (a ⊗ₜ[K] x)) : W) =
          (U (F (a ⊗ₜ[K] x)) : W)
        rw [LinearMap.baseChange_tmul]
        change (F (a ⊗ₜ[K] T x) : W) = (U (F (a ⊗ₜ[K] x)) : W)
        have hFT : (F (a ⊗ₜ[K] T x) : W) = E (a ⊗ₜ[K] (T x : V)) :=
          literalEquiv_tmul rho sigma E p hp q hq hshape a (T x)
        have hFx : (F (a ⊗ₜ[K] x) : W) = E (a ⊗ₜ[K] (x : V)) :=
          literalEquiv_tmul rho sigma E p hp q hq hshape a x
        have h := hE (a ⊗ₜ[K] (x : V))
        rw [LinearMap.baseChange_tmul] at h
        calc
          (F (a ⊗ₜ[K] T x) : W) = E (a ⊗ₜ[K] (T x : V)) := hFT
          _ = E (a ⊗ₜ[K] T0 (x : V)) := congrArg (fun v : V => E (a ⊗ₜ[K] v)) (hT x)
          _ = U0 (E (a ⊗ₜ[K] (x : V))) := h
          _ = U0 (F (a ⊗ₜ[K] x) : W) := congrArg U0 hFx.symm
          _ = (U (F (a ⊗ₜ[K] x)) : W) := (hU (F (a ⊗ₜ[K] x))).symm
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (F).toLinearEquiv.surjective x
  simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] using hF z

set_option pp.maxSteps 20000 in
#check original_selected_operator_conjugation
end Feit.B3LinearOriginalSelectedBaseChangeR49
