import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# The unique duality point in an odd torsor

This is the torsor argument of `exc:odd-duality` and
`exc:selective-odd-extension`. The torsor, its group action, and the
affine-inversion equation are literal inputs. The fixed point and its
invariance under every commuting map are derived. Constructing the torsor
of actual ordinary extensions and translating coefficient fixedness to
the character field remain separate obligations.
-/

namespace Feit.OddAffineTorsor

variable {G X : Type*} [CommGroup G] [Torsor G X]

/-- Affine inversion is stated on the actual torsor action. -/
def IsAffineInversion (f : X → X) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = g⁻¹ • f x

/-- Bijective squaring, rather than a chosen origin, is the essential
hypothesis. The unique point is independent of the origin used in this proof. -/
theorem exists_unique_fixed_of_square_bijective
    (hsquare : Function.Bijective (fun g : G => g ^ 2))
    (f : X → X) (hf : IsAffineInversion f) : ∃! x, f x = x := by
  classical
  let p : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨g, hg⟩ := hsquare.2 (f p /ₛ p)
  change g ^ 2 = f p /ₛ p at hg
  have hfp : f p = (g ^ 2) • p := by rw [hg, sdiv_smul]
  have hfix : f (g • p) = g • p := by
    rw [hf, hfp, ← mul_smul, pow_two, inv_mul_cancel_left]
  refine ⟨g • p, hfix, ?_⟩
  intro y hy
  let a : G := y /ₛ (g • p)
  have ha : a • (g • p) = y := sdiv_smul y (g • p)
  have hi : a⁻¹ = a := smul_right_cancel (g • p) (by
    rw [← hfix, ← hf, hfix, ha, hy])
  have hs : a ^ 2 = (1 : G) ^ 2 := by
    calc
      a ^ 2 = a⁻¹ * a := by rw [pow_two]; exact congrArg (· * a) hi.symm
      _ = 1 := inv_mul_cancel a
      _ = 1 ^ 2 := by simp
  have hone : a = 1 := hsquare.1 hs
  simpa only [hone, one_smul] using ha.symm

/-- Finite odd cardinality supplies bijective squaring. -/
theorem exists_unique_fixed [Finite G] (hodd : Odd (Nat.card G))
    (f : X → X) (hf : IsAffineInversion f) : ∃! x, f x = x :=
  exists_unique_fixed_of_square_bijective hodd.coprime_two_right.pow_left_bijective f hf

/-- Any map commuting with the affine operation fixes its unique point.
No separate invariant-point premise is supplied for that map. -/
theorem commuting_map_fixes [Finite G] (hodd : Odd (Nat.card G))
    (f : X → X) (hf : IsAffineInversion f) (x : X) (hx : f x = x)
    (s : X → X) (hs : Function.Commute f s) : s x = x := by
  obtain ⟨p, hp, hu⟩ := exists_unique_fixed hodd f hf
  have hsx : f (s x) = s x := by rw [hs x, hx]
  exact (hu (s x) hsx).trans (hu x hx).symm

/-- Actual duality maps on the torsor: j preserves twists, c inverts
twists and is involutive. Their common-value equation has exactly one solution. -/
theorem exists_unique_duality [Finite G] (hodd : Odd (Nat.card G))
    (j c : X → X) (hj : ∀ (g : G) x, j (g • x) = g • j x)
    (hc : IsAffineInversion c) (hc2 : Function.Involutive c) :
    ∃! x, j x = c x := by
  have hf : IsAffineInversion (c ∘ j) := by
    intro g x
    change c (j (g • x)) = g⁻¹ • c (j x)
    rw [hj]
    exact hc g (j x)
  obtain ⟨x, hx, hu⟩ := exists_unique_fixed hodd (c ∘ j) hf
  have hiff : ∀ y, (c ∘ j) y = y ↔ j y = c y := by
    intro y
    constructor
    · intro h
      have hh := congrArg c h
      change c (c (j y)) = c y at hh
      rwa [hc2 (j y)] at hh
    · intro h
      change c (j y) = y
      rw [h]
      exact hc2 y
  exact ⟨x, (hiff x).mp hx, fun y hy => hu y ((hiff y).mpr hy)⟩

/-- A coefficient operation commuting with both literal duality maps fixes
the uniquely selected point. This is the fixedness step before field descent. -/
theorem commuting_maps_fix_duality [Finite G] (hodd : Odd (Nat.card G))
    (j c : X → X) (hj : ∀ (g : G) x, j (g • x) = g • j x)
    (hc : IsAffineInversion c) (hc2 : Function.Involutive c)
    (x : X) (hx : j x = c x) (s : X → X)
    (hsj : Function.Commute j s) (hsc : Function.Commute c s) : s x = x := by
  obtain ⟨p, hp, hu⟩ := exists_unique_duality hodd j c hj hc hc2
  have hsx : j (s x) = c (s x) := by rw [hsj x, hx, hsc x]
  exact (hu (s x) hsx).trans (hu x hx).symm

end Feit.OddAffineTorsor
