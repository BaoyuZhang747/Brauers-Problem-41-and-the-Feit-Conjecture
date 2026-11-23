import Feit.SimpleRepresentationClasses
import Feit.InductionScalarTwist

/-! Scalar characters act on the actual finite simple-module classes.
The action is constructed from actual twists and their unique class, and its
equivalence witnesses and group laws are proved, not supplied as data. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation WreathTensor

universe u
variable {K G V : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]

local instance (ℓ : G →* Kˣ) (ρ : Representation K G V) [IsIrreducible ρ] :
    IsIrreducible (scalarTwist ℓ ρ) := (scalarTwist_irreducible_iff ℓ ρ).mpr inferInstance

omit [Finite G] in
@[simp] theorem scalarTwist_one (ρ : Representation K G V) : scalarTwist 1 ρ = ρ := by
  ext g v
  simp

omit [Finite G] in
theorem scalarTwist_mul (ℓ m : G →* Kˣ) (ρ : Representation K G V) :
    scalarTwist (ℓ * m) ρ = scalarTwist ℓ (scalarTwist m ρ) := by
  ext g v
  simp [smul_smul]

def twist (ℓ : G →* Kˣ) (c : Class K G) : Class K G :=
  classOf (scalarTwist ℓ (representation K G c))

/-- The class action is accompanied by an actual equivalence of representations. -/
def twistEquiv (ℓ : G →* Kˣ) (c : Class K G) :
    Equiv (representation K G (twist ℓ c)) (scalarTwist ℓ (representation K G c)) :=
  (equivClassOf _).symm

@[simp] theorem twist_one (c : Class K G) : twist 1 c = c := by
  simp [twist]

set_option backward.isDefEq.respectTransparency false in
theorem twist_mul (ℓ m : G →* Kˣ) (c : Class K G) :
    twist (ℓ * m) c = twist ℓ (twist m c) := by
  have h := classOf_eq_of_equiv _ _
    (InductionScalarTwist.mapEquiv ℓ (equivClassOf (scalarTwist m (representation K G c))))
  simpa only [twist, ← scalarTwist_mul] using h

instance : MulAction (G →* Kˣ) (Class K G) where
  smul := twist
  one_smul := twist_one
  mul_smul := twist_mul

@[simp] theorem smul_eq_twist (ℓ : G →* Kˣ) (c : Class K G) : ℓ • c = twist ℓ c := rfl

def twistPermutation (ℓ : G →* Kˣ) : _root_.Equiv.Perm (Class K G) :=
  MulAction.toPerm ℓ

@[simp] theorem twistPermutation_apply (ℓ : G →* Kˣ) (c : Class K G) :
    twistPermutation ℓ c = twist ℓ c := rfl

end Feit.SimpleRepresentationClasses
