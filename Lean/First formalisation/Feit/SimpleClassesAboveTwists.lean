import Feit.SimpleClassTwists
import Feit.ModularTwistMultiplicity

/-! The finite family of all actual simple classes above a prescribed normal
constituent, with its constructed quotient-line action. Prime divisibility
therefore needs no representative coverage or twist-action premise. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation WreathTensor
open scoped BigOperators

universe u
variable {K G V P : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [Group P]
  (N : Subgroup G) (ρ : Representation K N V)

def IsAbove (c : Class K G) : Prop :=
  ∃ f : IntertwiningMap ρ ((representation K G c).comp N.subtype), f ≠ 0

def Above := {c : Class K G // IsAbove N ρ c}

instance : Finite (Above N ρ) := inferInstanceAs (Finite {c : Class K G // IsAbove N ρ c})
instance : Fintype (Above N ρ) := Fintype.ofFinite _
instance : DecidableEq (Above N ρ) := Classical.decEq _

set_option backward.isDefEq.respectTransparency false in
/-- A line trivial on the normal subgroup preserves actual occurrence. -/
theorem isAbove_twist (ℓ : G →* Kˣ) (hℓ : ∀ n : N, ℓ n = 1)
    (c : Class K G) (hc : IsAbove N ρ c) : IsAbove N ρ (twist ℓ c) := by
  obtain ⟨f, hf⟩ := hc
  let E := twistEquiv ℓ c
  let g : IntertwiningMap ρ ((representation K G (twist ℓ c)).comp N.subtype) :=
    { toLinearMap := E.symm.toLinearMap.comp f.toLinearMap
      isIntertwining' n := by
        ext v
        change E.symm (f (ρ n v)) = representation K G (twist ℓ c) n (E.symm (f v))
        rw [f.isIntertwining]
        change E.symm (representation K G c (n : G) (f v)) = _
        have he : E.symm ((ℓ n : K) • representation K G c n (f v)) =
            representation K G (twist ℓ c) n (E.symm (f v)) :=
          Representation.IntertwiningMap.isIntertwining _ _ E.symm.toIntertwiningMap (n : G) (f v)
        rw [hℓ n] at he
        simpa only [Units.val_one, one_smul] using he }
  refine ⟨g, fun hz => hf ?_⟩
  ext v
  apply E.symm.injective
  have hv := DFunLike.congr_fun hz v
  change E.symm (f v) = 0 at hv
  simpa using hv

variable (ν : P →* (G →* Kˣ)) (hKill : ∀ (p : P) (n : N), ν p n = 1)

def aboveTwist (p : P) (c : Above N ρ) : Above N ρ :=
  ⟨twist (ν p) c.val, isAbove_twist N ρ (ν p) (hKill p) c.val c.property⟩

abbrev aboveAction : MulAction P (Above N ρ) where
  smul := aboveTwist N ρ ν hKill
  one_smul c := by
    apply Subtype.ext
    change twist (ν 1) c.val = c.val
    rw [map_one, twist_one]
  mul_smul p q c := by
    apply Subtype.ext
    change twist (ν (p * q)) c.val = twist (ν p) (twist (ν q) c.val)
    rw [map_mul, twist_mul]

/-- Actual equivalences witness every element of the constructed class action. -/
def aboveTwistEquiv (p : P) (c : Above N ρ) :
    Equiv (representation K G (aboveTwist N ρ ν hKill p c).val)
      (scalarTwist (ν p) (representation K G c.val)) := twistEquiv (ν p) c.val

variable [IsAlgClosed K] [N.Normal] [IsCyclic (G ⧸ N)] [IsIrreducible ρ]

/-- The prime-action divisibility statement on all actual simple classes above
the prescribed constituent. The finite family and action are constructed here. -/
theorem prime_dvd_weight_sum [Finite P]
    (p : ℕ) [Fact p.Prime] (hcard : Nat.card P = p)
    (hne : ∃ g : P, (ν g).comp (NormalRepresentationInertia.inertia N ρ).subtype ≠ 1)
    (w : Above N ρ → ℕ)
    (hinv : ∀ g c, w (aboveTwist N ρ ν hKill g c) = w c) : p ∣ ∑ c, w c := by
  let := aboveAction N ρ ν hKill
  exact ModularTwistMultiplicity.prime_dvd_multiplicity_sum N ρ ν
    (fun c : Above N ρ => Carrier K G c.val)
    (fun c : Above N ρ => representation K G c.val)
    p hcard hne (fun c => c.property) hKill
    (fun g c => ⟨aboveTwistEquiv N ρ ν hKill g c⟩) w hinv

end Feit.SimpleRepresentationClasses
