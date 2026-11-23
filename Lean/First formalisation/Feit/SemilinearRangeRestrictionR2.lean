import Feit.IdempotentRangeRestrictionR2
import Mathlib.Algebra.Module.Equiv.Basic

/-! Concrete restriction of semilinear maps commuting with an actual linear
operator. The range is the literal range, its semilinear action is unchanged
on vectors, and composition and iteration relations are inherited.
-/

noncomputable section
namespace Feit.SemilinearRangeRestrictionR2

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (e : Module.End K V)

/-- Commutation directly proves preservation of the actual range. -/
def restrict {σ : K →+* K} (T : V →ₛₗ[σ] V)
    (hT : ∀ x, e (T x) = T (e x)) :
    LinearMap.range e →ₛₗ[σ] LinearMap.range e where
  toFun x := ⟨T x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨T y, (hT y).trans (congrArg T hy)⟩⟩
  map_add' x y := Subtype.ext (map_add T x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ T a x.val)

@[simp] theorem restrict_apply {σ : K →+* K} (T : V →ₛₗ[σ] V)
    (hT : ∀ x, e (T x) = T (e x)) (x : LinearMap.range e) :
    (restrict e T hT x).val = T x.val := rfl

/-- Composition is literal, including its composed coefficient homomorphism. -/
theorem restrict_comp {σ τ υ : K →+* K} [RingHomCompTriple σ τ υ]
    (T : V →ₛₗ[σ] V) (U : V →ₛₗ[τ] V)
    (hT : ∀ x, e (T x) = T (e x)) (hU : ∀ x, e (U x) = U (e x)) :
    restrict e (U.comp T) (fun x => (hU (T x)).trans (congrArg U (hT x))) =
      (restrict e U hU).comp (restrict e T hT) := by
  ext x
  rfl

/-- Iteration of restricted maps agrees with the original iteration on every
vector, regardless of the coefficient homomorphism's order. -/
theorem restrict_iterate_apply {σ : K →+* K} (T : V →ₛₗ[σ] V)
    (hT : ∀ x, e (T x) = T (e x)) (m : ℕ) (x : LinearMap.range e) :
    (((restrict e T hT : LinearMap.range e → LinearMap.range e)^[m]) x).val =
      ((T : V → V)^[m]) x.val := by
  induction m with
  | zero => rfl
  | succ m hm =>
    simp only [Function.iterate_succ_apply', restrict_apply, hm]

/-- A power/iteration relation restricts as the same actual function equality. -/
theorem iteration_relation {σ τ : K →+* K} (T : V →ₛₗ[σ] V) (U : V →ₛₗ[τ] V)
    (hT : ∀ x, e (T x) = T (e x)) (hU : ∀ x, e (U x) = U (e x))
    (m : ℕ) (h : (T : V → V)^[m] = (U : V → V)) :
    (restrict e T hT : LinearMap.range e → LinearMap.range e)^[m] =
      (restrict e U hU : LinearMap.range e → LinearMap.range e) := by
  funext x
  apply Subtype.ext
  rw [restrict_iterate_apply, h]
  rfl

variable (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (u : V ≃ₛₗ[σ.toRingHom] V)

/-- The fixed-conjugation hypothesis gives literal commutation with e. -/
theorem commutes_of_conjugation_fixed
    (hu : ∀ x, u (e (u.symm x)) = e x) : ∀ x, e (u x) = u (e x) := by
  intro x
  simpa only [LinearEquiv.symm_apply_apply] using (hu (u x)).symm

theorem inverse_commutes (hu : ∀ x, e (u x) = u (e x)) :
    ∀ x, e (u.symm x) = u.symm (e x) := by
  intro x
  apply u.injective
  have h := hu (u.symm x)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- An invertible semilinear operator restricts to an actual semilinear
equivalence of the range; its inverse is the restricted original inverse. -/
def restrictEquiv (hu : ∀ x, e (u x) = u (e x)) :
    LinearMap.range e ≃ₛₗ[σ.toRingHom] LinearMap.range e where
  toFun := restrict e u.toLinearMap hu
  invFun := restrict e u.symm.toLinearMap (inverse_commutes e σ u hu)
  left_inv x := Subtype.ext (u.symm_apply_apply x.val)
  right_inv x := Subtype.ext (u.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add u x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ u a x.val)

@[simp] theorem restrictEquiv_apply (hu : ∀ x, e (u x) = u (e x))
    (x : LinearMap.range e) : (restrictEquiv e σ u hu x).val = u x.val := rfl

end Feit.SemilinearRangeRestrictionR2
