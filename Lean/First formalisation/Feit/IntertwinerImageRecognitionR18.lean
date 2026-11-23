import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Algebra.Algebra.Equiv

/-! Recognize the full self-intertwiner algebra from an actual faithful
endomorphism-algebra realization with exactly the same linear image. -/
noncomputable section
namespace Feit.IntertwinerImageRecognitionR18
open Representation

variable {R G V A : Type*} [CommRing R] [Monoid G]
  [AddCommGroup V] [Module R V] [Semiring A] [Algebra R A]
  (rho : Representation R G V)
  (E : A →ₐ[R] Module.End R V)
  (himage : LinearMap.range E.toLinearMap ≤
    LinearMap.range (IntertwiningMap.toLinearMapl (ρ := rho) (σ := rho)))

def lift : A →ₐ[R] IntertwiningMap rho rho where
  toFun a :=
    { toLinearMap := E a
      isIntertwining' g := by
        obtain ⟨T, hT⟩ := himage (show E a ∈ LinearMap.range E.toLinearMap from ⟨a, rfl⟩)
        change T.toLinearMap = E a at hT
        rw [← hT]
        exact T.isIntertwining' g }
  map_zero' := IntertwiningMap.ext (map_zero E)
  map_one' := IntertwiningMap.ext (map_one E)
  map_add' a b := IntertwiningMap.ext (map_add E a b)
  map_mul' a b := IntertwiningMap.ext (map_mul E a b)
  commutes' r := by
    apply IntertwiningMap.ext
    change E (algebraMap R A r) = (algebraMap R (IntertwiningMap rho rho) r).toLinearMap
    rw [E.commutes]
    ext v
    simp only [IntertwiningMap.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply]
    rfl

@[simp] theorem lift_toLinearMap (a : A) :
    (lift rho E himage a).toLinearMap = E a := rfl

theorem lift_injective (hE : Function.Injective E) :
    Function.Injective (lift rho E himage) := by
  intro a b h
  apply hE
  exact congrArg (fun T : IntertwiningMap rho rho => T.toLinearMap) h

theorem lift_surjective
    (hrange : LinearMap.range E.toLinearMap =
      LinearMap.range (IntertwiningMap.toLinearMapl (ρ := rho) (σ := rho))) :
    Function.Surjective (lift rho E himage) := by
  intro T
  have hT : T.toLinearMap ∈ LinearMap.range E.toLinearMap := by
    rw [hrange]
    exact ⟨T, rfl⟩
  obtain ⟨a, ha⟩ := hT
  exact ⟨a, IntertwiningMap.ext ha⟩

def equiv (hE : Function.Injective E)
    (hrange : LinearMap.range E.toLinearMap =
      LinearMap.range (IntertwiningMap.toLinearMapl (ρ := rho) (σ := rho))) :
    A ≃ₐ[R] IntertwiningMap rho rho :=
  AlgEquiv.ofBijective (lift rho E hrange.le)
    ⟨lift_injective rho E hrange.le hE, lift_surjective rho E hrange.le hrange⟩

@[simp] theorem equiv_toLinearMap (hE : Function.Injective E)
    (hrange : LinearMap.range E.toLinearMap =
      LinearMap.range (IntertwiningMap.toLinearMapl (ρ := rho) (σ := rho))) (a : A) :
    (equiv rho E hE hrange a).toLinearMap = E a := rfl

end Feit.IntertwinerImageRecognitionR18
