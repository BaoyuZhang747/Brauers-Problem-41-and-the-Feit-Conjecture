import Feit.RationalHeckeCornerR2
import Feit.SemilinearRangeRestrictionR2

/-! The semilinear clause for actual rational Hecke actions. A coefficient
automorphism fixes rational scalars automatically. If conjugation fixes the
rational action, restriction to the literal image of each rational element
is a proved semilinear equivalence. This applies in particular to the exact
rational idempotents in RationalHeckeCornerR2, and is valid for arbitrary
rational elements without a primitive-idempotent premise.
-/

noncomputable section
namespace Feit.RationalHeckeSemilinearR2
open TensorProduct

variable {K A G V : Type*} [Field K] [CharZero K]
  [Semiring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

/-- The actual action of a rational element, before any matrix coordinates. -/
def rationalAction (a : A) : Module.End K V :=
  (α (1 ⊗ₜ[ℚ] a)).toLinearMap

variable (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

theorem coefficient_fixes_rational (q : ℚ) :
    σ (algebraMap ℚ K q) = algebraMap ℚ K q :=
  RingHom.map_rat_algebraMap σ.toRingHom q

variable (u : V ≃ₛₗ[σ.toRingHom] V)

/-- Fixed conjugation on the rational algebra is an operator condition on
the original space, from which range preservation will be derived. -/
def FixesRationalAction : Prop :=
  ∀ a : A, ∀ x : V, u (rationalAction ρ α a (u.symm x)) = rationalAction ρ α a x

theorem fixesRationalAction_of_full_conjugation_fixed
    (hu : ∀ f : Representation.IntertwiningMap ρ ρ, ∀ x,
      u (f (u.symm x)) = f x) : FixesRationalAction ρ α σ u :=
  fun a x => hu (α (1 ⊗ₜ[ℚ] a)) x

theorem commutes_rationalAction (hu : FixesRationalAction ρ α σ u) (a : A) :
    ∀ x, rationalAction ρ α a (u x) = u (rationalAction ρ α a x) :=
  SemilinearRangeRestrictionR2.commutes_of_conjugation_fixed
    (rationalAction ρ α a) σ u (hu a)

/-- The source operator preserves the literal original rational image,
and its inverse does too; no invariant-range conclusion is supplied. -/
def restrictRationalRange (hu : FixesRationalAction ρ α σ u) (a : A) :
    LinearMap.range (rationalAction ρ α a) ≃ₛₗ[σ.toRingHom]
      LinearMap.range (rationalAction ρ α a) :=
  SemilinearRangeRestrictionR2.restrictEquiv (rationalAction ρ α a) σ u
    (commutes_rationalAction ρ α σ u hu a)

@[simp] theorem restrictRationalRange_apply (hu : FixesRationalAction ρ α σ u)
    (a : A) (x : LinearMap.range (rationalAction ρ α a)) :
    (restrictRationalRange ρ α σ u hu a x).val = u x.val := rfl

theorem restrictRationalRange_iterate (hu : FixesRationalAction ρ α σ u)
    (a : A) (m : ℕ) (x : LinearMap.range (rationalAction ρ α a)) :
    (((restrictRationalRange ρ α σ u hu a :
      LinearMap.range (rationalAction ρ α a) → LinearMap.range (rationalAction ρ α a))^[m])
        x).val = ((u : V → V)^[m]) x.val :=
  SemilinearRangeRestrictionR2.restrict_iterate_apply (rationalAction ρ α a)
    u.toLinearMap (commutes_rationalAction ρ α σ u hu a) m x

/-- In particular an actual order relation on the original semilinear
operator remains the identical iteration relation on the rational image. -/
theorem restrictRationalRange_power_eq_id (hu : FixesRationalAction ρ α σ u)
    (a : A) (m : ℕ) (h : (u : V → V)^[m] = id) :
    (restrictRationalRange ρ α σ u hu a :
      LinearMap.range (rationalAction ρ α a) → LinearMap.range (rationalAction ρ α a))^[m] =
      id := by
  funext x
  apply Subtype.ext
  rw [restrictRationalRange_iterate, h]
  rfl

end Feit.RationalHeckeSemilinearR2
