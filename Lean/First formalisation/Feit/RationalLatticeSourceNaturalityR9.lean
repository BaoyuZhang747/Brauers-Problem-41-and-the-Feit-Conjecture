import Feit.RationalLatticeSourcePointsR8

/-! Naturality of the literal SAME-psi sourcepoints under adjoint integral
maps. The forward maps need not be invertible. A common scalar period is
explicit; geometric torus inclusions remain separate applications. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeSourceNaturalityR9
open RationalLatticeDenominatorR8 RationalLatticeSourcePointsR8
variable (X X' : Type*) [AddCommGroup X] [AddCommGroup X']
  (f : AddMonoid.End X) (f' : AddMonoid.End X') (u : X →+ X')
  (hu : ∀ x, u (f x) = f' (u x))

include hu in
theorem pow_natural (i : ℕ) (x : X) : u ((f^i) x) = (f'^i) (u x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change u ((f^i) (f x)) = (f'^i) (f' (u x))
    rw [ih, hu]

include hu in
theorem numerator_natural (m : ℕ) (x : X) :
    u (numerator X f m x) = numerator X' f' m (u x) := by
  unfold numerator
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => pow_natural X X' f f' u hu i x)

def cokernelMap : (X ⧸ (f-1).range) →+ (X' ⧸ (f'-1).range) :=
  QuotientAddGroup.map _ _ u (by
    rintro _ ⟨x, rfl⟩
    refine ⟨u x, ?_⟩
    change f' (u x)-u x = u (f x-x)
    rw [map_sub, hu])

@[simp] theorem cokernelMap_mk (x : X) :
    cokernelMap X X' f f' u hu (QuotientAddGroup.mk' (f-1).range x) =
      QuotientAddGroup.mk' (f'-1).range (u x) := rfl

variable (Y Y' : Type*) [AddCommGroup Y] [AddCommGroup Y']
  (p : X →+ Y →+ ℤ) (p' : X' →+ Y' →+ ℤ)
  (g : AddMonoid.End Y) (g' : AddMonoid.End Y')
  (v : Y' →+ Y) (hpair : ∀ x y, p' (u x) y = p x (v y))
  (m : ℕ) (c : ℤ) (hc : (c : ℚ) ≠ 1)
  (hperiod : f^m = c • (1 : AddMonoid.End X))
  (hperiod' : f'^m = c • (1 : AddMonoid.End X'))
  (hadj : ∀ x y, p (f x) y = p x (g y))
  (hadj' : ∀ x y, p' (f' x) y = p' x (g' y))
  (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell)

include hpair in
theorem points_natural (x : X ⧸ (f-1).range) (y : Y') :
    points X' Y' p' f' g' m c hc hperiod' hadj' L ell psi hcop
      (cokernelMap X X' f f' u hu x) y =
    points X Y p f g m c hc hperiod hadj L ell psi hcop x (v y) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (f-1).range x
  rw [cokernelMap_mk]
  apply Additive.toMul.injective
  apply psi.injective
  apply Subtype.ext
  rw [points_mk_psi, points_mk_psi,
    ←numerator_natural X X' f f' u hu m a, hpair]

include hpair in
theorem points_comp (x : X ⧸ (f-1).range) :
    points X' Y' p' f' g' m c hc hperiod' hadj' L ell psi hcop
      (cokernelMap X X' f f' u hu x) =
    (points X Y p f g m c hc hperiod hadj L ell psi hcop x).comp v := by
  apply AddMonoidHom.ext
  intro y
  exact points_natural X X' f f' u hu Y Y' p p' g g' v hpair
    m c hc hperiod hperiod' hadj hadj' L ell psi hcop x y

end Feit.RationalLatticeSourceNaturalityR9
