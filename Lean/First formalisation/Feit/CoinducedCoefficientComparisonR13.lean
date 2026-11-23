import Feit.RadicalSumAutomorphismCovarianceR12

/-! A fixed coefficient equivalence acts pointwise on the actual coinduced
carriers. It preserves the radical sums and the original inverse-pullback
operators, so the same comparison is available on both parabolics. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedCoefficientComparisonR13

section Coinduction
variable {K G V W : Type*} [Semiring K] [Group G]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
  (P : Subgroup G) (ρ : Representation K P V) (σ : Representation K P W)

def coindEquiv (e : Representation.Equiv ρ σ) :
    Representation.Equiv (Representation.coind P.subtype ρ)
      (Representation.coind P.subtype σ) where
  toLinearEquiv :=
    { toLinearMap := (Representation.coindMap P.subtype e.toIntertwiningMap).toLinearMap
      invFun f := Representation.coindMap P.subtype e.symm.toIntertwiningMap f
      left_inv f := by
        apply Subtype.ext
        funext x
        change e.symm (e (f.val x)) = f.val x
        exact Representation.Equiv.symm_apply_apply e _
      right_inv f := by
        apply Subtype.ext
        funext x
        change e (e.symm (f.val x)) = f.val x
        exact Representation.Equiv.apply_symm_apply e _ }
  isIntertwining' := (Representation.coindMap P.subtype e.toIntertwiningMap).isIntertwining'

theorem coindEquiv_apply (e : Representation.Equiv ρ σ)
    (f : Representation.coindV P.subtype ρ) (x : G) :
    (coindEquiv P ρ σ e f).val x = e (f.val x) := rfl

def inflatedEquiv {L : Type*} [Group L] (π : P →* L)
    (τ : Representation K L V) (υ : Representation K L W)
    (e : Representation.Equiv τ υ) :
    Representation.Equiv (Representation.coind P.subtype (τ.comp π))
      (Representation.coind P.subtype (υ.comp π)) :=
  coindEquiv P (τ.comp π) (υ.comp π)
    (Representation.Equiv.mk e.toLinearEquiv (fun p => e.isIntertwining' (π p)))

theorem inflatedEquiv_apply {L : Type*} [Group L] (π : P →* L)
    (τ : Representation K L V) (υ : Representation K L W)
    (e : Representation.Equiv τ υ)
    (f : Representation.coindV P.subtype (τ.comp π)) (x : G) :
    (inflatedEquiv P π τ υ e f).val x = e (f.val x) := rfl
end Coinduction

section Operators
open FiniteFunctionRadicalTraceR12 RadicalSumAutomorphismCovarianceR12
variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

def pointwise (e : V ≃ₗ[ℂ] W) : (G → V) ≃ₗ[ℂ] (G → W) :=
  LinearEquiv.piCongrRight (fun _ : G => e)

theorem pointwise_apply (e : V ≃ₗ[ℂ] W) (f : G → V) (x : G) :
    pointwise e f x = e (f x) := rfl

theorem pointwise_radical (e : V ≃ₗ[ℂ] W) (U : Subgroup G) (f : G → V) :
    pointwise e (leftRadicalSum U f) = leftRadicalSum U (pointwise e f) := by
  funext x
  change e (∑ u : U, f ((u : G)⁻¹ * x)) = ∑ u : U, e (f ((u : G)⁻¹ * x))
  exact map_sum e _ _

theorem pointwise_normalized_radical (e : V ≃ₗ[ℂ] W) (U : Subgroup G)
    (c : ℂ) (f : G → V) :
    pointwise e ((c • leftRadicalSum U) f) =
      (c • leftRadicalSum U) (pointwise e f) := by
  change pointwise e (c • leftRadicalSum U f) = c • leftRadicalSum U (pointwise e f)
  rw [map_smul, pointwise_radical]

theorem pointwise_transport (e : V ≃ₗ[ℂ] W) (a : MulAut G)
    (q : Module.End ℂ V) (r : Module.End ℂ W)
    (hq : ∀ v, e (q v) = r (e v)) (f : G → V) :
    pointwise e (transport a q f) = transport a r (pointwise e f) := by
  funext x
  exact hq (f (a.symm x))

theorem pointwise_upper (e : V ≃ₗ[ℂ] W) (a : MulAut G)
    (q : Module.End ℂ V) (r : Module.End ℂ W)
    (hq : ∀ v, e (q v) = r (e v)) (U : Subgroup G) (c : ℂ)
    (b : Bool) (f : G → V) :
    pointwise e (if b then (c • leftRadicalSum U) (transport a q f)
      else transport a q f) =
      if b then (c • leftRadicalSum U) (transport a r (pointwise e f))
      else transport a r (pointwise e f) := by
  cases b
  · exact pointwise_transport e a q r hq f
  · change pointwise e ((c • leftRadicalSum U) (transport a q f)) = _
    rw [pointwise_normalized_radical, pointwise_transport e a q r hq, if_pos rfl]
end Operators

end Feit.CoinducedCoefficientComparisonR13
