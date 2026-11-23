import Feit.G2CoxeterEigenspacePullbackR29

/-! The literal gallery eigenkernel for an arbitrary nonzero Frobenius eigenvalue.
The geometric maps and their power/covariance are reused unchanged. This extracts
only the scalar-independent restriction argument; it assumes no operator period,
normalized extension, character recognition or cohomological return. -/
noncomputable section
namespace Feit.CoxeterGalleryEigenkernelR30
open Feit.EndomorphismFixedPeriodR11 Feit.G2CoxeterOriginalGalleryR29
open Feit.G2CoxeterEigenspacePullbackR29
  (admissible admissibleAction admissibleFrobenius admissibleExceptional)
open Feit.ModularCyclicExtension (scalarUnit)
open MulOpposite

variable {X B : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  (D : Geometry (B := B) sigma f hr)
  {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  (P : (admissible D)ᵐᵒᵖ →* Module.End K W) (lambda : Kˣ)

/-- The actual full Frobenius eigenkernel, with no fixed characteristic formula. -/
def eigenSpace : Submodule K W :=
  Module.End.eigenspace (P (op (admissibleFrobenius D))) (lambda : K)

theorem eigenSpace_stable (m : (admissible D)ᵐᵒᵖ) (x : W)
    (hx : x ∈ eigenSpace D P lambda) : P m x ∈ eigenSpace D P lambda := by
  have hc := G2CoxeterEigenspacePullbackR29.pullback_commutes D P m.unop
  have he := congrArg (fun a : Module.End K W => a x) hc.eq.symm
  change P (op (admissibleFrobenius D)) (P m x) =
    P m (P (op (admissibleFrobenius D)) x) at he
  apply Module.End.mem_eigenspace_iff.mpr
  calc
    _ = P m (P (op (admissibleFrobenius D)) x) := he
    _ = P m ((lambda : K) • x) :=
      congrArg (P m) (Module.End.mem_eigenspace_iff.mp hx)
    _ = (lambda : K) • P m x := (P m).map_smul _ _

/-- Restriction of that same contravariant pullback to the literal eigenkernel. -/
def restrictedPullback : (admissible D)ᵐᵒᵖ →* Module.End K (eigenSpace D P lambda) where
  toFun m := (P m).restrict (eigenSpace_stable D P lambda m)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun a : Module.End K W => a x.val) (map_one P)
  map_mul' m n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun a : Module.End K W => a x.val) (map_mul P m n)

theorem frobenius_scalar : restrictedPullback D P lambda (op (admissibleFrobenius D)) =
    (scalarUnit (V := eigenSpace D P lambda) (lambda)).val := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact Module.End.mem_eigenspace_iff.mp x.property

theorem exceptional_pullback_power :
    restrictedPullback D P lambda (op (admissibleExceptional D)) ^ (2 * f) =
      (scalarUnit (V := eigenSpace D P lambda) (lambda ^ (f + 1))).val := by
  have ht : admissibleExceptional D ^ (2 * f) = admissibleFrobenius D ^ (f + 1) := by
    apply Subtype.ext
    exact exceptional_power D
  calc
    _ = restrictedPullback D P lambda (op (admissibleExceptional D ^ (2 * f))) := by
      rw [op_pow, map_pow]
    _ = restrictedPullback D P lambda (op (admissibleFrobenius D ^ (f + 1))) :=
      congrArg (fun m => restrictedPullback D P lambda (op m)) ht
    _ = restrictedPullback D P lambda (op (admissibleFrobenius D)) ^ (f + 1) := by
      rw [op_pow, map_pow]
    _ = _ := by rw [frobenius_scalar, map_pow, Units.val_pow_eq_pow_val]

/-- Invertibility follows from the proved positive power and nonzero lambda. -/
def exceptionalPullbackUnit : (Module.End K (eigenSpace D P lambda))ˣ :=
  Units.ofPow (scalarUnit (lambda ^ (f + 1)))
    (restrictedPullback D P lambda (op (admissibleExceptional D))) hr.ne'
    (exceptional_pullback_power D P lambda)

theorem exceptionalPullbackUnit_val : (exceptionalPullbackUnit D P lambda).val =
    restrictedPullback D P lambda (op (admissibleExceptional D)) := rfl

/-- The manuscript's A is inverse pullback, not forward pullback. -/
def exceptionalOperator : (Module.End K (eigenSpace D P lambda))ˣ :=
  (exceptionalPullbackUnit D P lambda)⁻¹

theorem exceptionalOperator_power : exceptionalOperator D P lambda ^ (2 * f) =
    scalarUnit ((lambda ^ (f + 1))⁻¹) := by
  have ht : exceptionalPullbackUnit D P lambda ^ (2 * f) =
      scalarUnit (lambda ^ (f + 1)) := by
    apply Units.ext
    exact exceptional_pullback_power D P lambda
  change (exceptionalPullbackUnit D P lambda)⁻¹ ^ (2 * f) = _
  rw [inv_pow, ht, map_inv]

/-- The group representation also uses inverse pullback, on the SAME kernel. -/
def normal : Representation K (fixed sigma (2 * f)) (eigenSpace D P lambda) where
  toFun g := restrictedPullback D P lambda (op (admissibleAction D (g⁻¹)))
  map_one' := by rw [inv_one, map_one, op_one, map_one]
  map_mul' g h := by rw [mul_inv_rev, map_mul, op_mul, map_mul]

theorem exceptionalOperator_covariance (g : fixed sigma (2 * f)) :
    (exceptionalOperator D P lambda).val * normal D P lambda g *
      (exceptionalOperator D P lambda).inv =
        normal D P lambda (automorphism sigma (2 * f) hr g) := by
  have ht : admissibleExceptional D * admissibleAction D (g⁻¹) =
      admissibleAction D (automorphism sigma (2 * f) hr (g⁻¹)) * admissibleExceptional D := by
    apply Subtype.ext
    exact exceptional_covariance D (g⁻¹)
  have he := congrArg (fun m => restrictedPullback D P lambda (op m)) ht
  simp only [op_mul, map_mul, map_inv] at he
  change normal D P lambda g * (exceptionalPullbackUnit D P lambda).val =
    (exceptionalPullbackUnit D P lambda).val *
      normal D P lambda (automorphism sigma (2 * f) hr g) at he
  change (exceptionalPullbackUnit D P lambda).inv * normal D P lambda g *
    (exceptionalPullbackUnit D P lambda).val = _
  calc
    _ = (exceptionalPullbackUnit D P lambda).inv *
        (normal D P lambda g * (exceptionalPullbackUnit D P lambda).val) := mul_assoc _ _ _
    _ = (exceptionalPullbackUnit D P lambda).inv *
        ((exceptionalPullbackUnit D P lambda).val *
          normal D P lambda (automorphism sigma (2 * f) hr g)) := congrArg _ he
    _ = _ := by rw [← mul_assoc, Units.inv_val, one_mul]

end Feit.CoxeterGalleryEigenkernelR30
