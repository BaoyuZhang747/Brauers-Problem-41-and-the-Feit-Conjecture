import Feit.IntegralReduction
import Feit.ScalarExtensionHom

/-! Computational representation equivalences for the literal tensor scalar
extension. They connect integral representations to the finite-coordinate
ordinary realization without a character or decomposition assumption. -/

noncomputable section
namespace Feit.IntegralReduction

open scoped TensorProduct

section Equivalence
variable {O F G V W : Type*} [CommRing O] [CommRing F] [Algebra O F]
  [Monoid G] [AddCommGroup V] [AddCommGroup W] [Module O V] [Module O W]
  {ρ : Representation O G V} {σ : Representation O G W}

def baseChangeEquiv (e : Representation.Equiv ρ σ) :
    Representation.Equiv (baseChange (k := F) ρ) (baseChange (k := F) σ) where
  __ := e.toLinearEquiv.baseChange O F V W
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul a v =>
      change (e.toLinearEquiv.baseChange O F V W) (a ⊗ₜ[O] ρ g v) =
        baseChange σ g ((e.toLinearEquiv.baseChange O F V W) (a ⊗ₜ[O] v))
      simp only [LinearEquiv.baseChange_tmul, baseChange_tmul]
      exact congrArg (fun x => a ⊗ₜ[O] x)
        (congrArg (fun f : V →ₗ[O] W => f v) (e.isIntertwining' g))

@[simp] theorem baseChangeEquiv_tmul (e : Representation.Equiv ρ σ) (a : F) (v : V) :
    baseChangeEquiv e (a ⊗ₜ[O] v) = a ⊗ₜ[O] e v := rfl

end Equivalence

section Coordinates
variable {K F G ι : Type*} [Field K] [Field F] [Algebra K F]
  [Monoid G] [Fintype ι] [DecidableEq ι]

def coordinateBaseChangeEquiv (ρ : Representation K G (ι → K)) :
    Representation.Equiv (baseChange (k := F) ρ)
      (coordinateScalarExtension (algebraMap K F) ρ) where
  __ := TensorProduct.piScalarRight K F F ι
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact finiteEquations_baseChange_commute (ρ g)
      (coordinateScalarExtension (algebraMap K F) ρ g) (by
        intro v
        funext i
        change Matrix.mulVec ((LinearMap.toMatrix' (ρ g)).map (algebraMap K F))
          ((algebraMap K F) ∘ v) i = algebraMap K F (ρ g v i)
        rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]) x

@[simp] theorem coordinateBaseChangeEquiv_tmul (ρ : Representation K G (ι → K))
    (a : F) (v : ι → K) (i : ι) :
    coordinateBaseChangeEquiv ρ (a ⊗ₜ[K] v) i = v i • a := rfl

end Coordinates
end Feit.IntegralReduction
