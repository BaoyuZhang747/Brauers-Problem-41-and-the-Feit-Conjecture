import Feit.SimpleRepresentationClasses
import Feit.CharacterTransport

/-! Group automorphisms act on the actual finite simple representation
classes by pullback. Inverse pullback gives the left-action convention. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation

universe u
variable {K G V W : Type u} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def pull (φ : MulAut G) (ρ : Representation K G V) : Representation K G V :=
  ρ.comp φ.symm.toMonoidHom

local instance (φ : MulAut G) (ρ : Representation K G V) [IsIrreducible ρ] :
    IsIrreducible (pull φ ρ) :=
  (isIrreducible_comp_iff_of_surjective ρ φ.symm.toMonoidHom φ.symm.surjective).mpr
    inferInstance

def pullEquiv (φ : MulAut G) {ρ : Representation K G V} {τ : Representation K G W}
    (e : Equiv ρ τ) : Equiv (pull φ ρ) (pull φ τ) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' g := e.isIntertwining' (φ.symm g)

@[simp] theorem pull_one (ρ : Representation K G V) : pull 1 ρ = ρ := by
  ext g v
  rfl

theorem pull_mul (φ ψ : MulAut G) (ρ : Representation K G V) :
    pull (φ * ψ) ρ = pull φ (pull ψ ρ) := by
  ext g v
  rfl

variable [Finite G]

def automorphism (φ : MulAut G) (c : Class K G) : Class K G :=
  classOf (pull φ (representation K G c))

def automorphismEquiv (φ : MulAut G) (c : Class K G) :
    Equiv (representation K G (automorphism φ c)) (pull φ (representation K G c)) :=
  (equivClassOf _).symm

@[simp] theorem automorphism_one (c : Class K G) : automorphism 1 c = c := by
  simp [automorphism]

set_option backward.isDefEq.respectTransparency false in
theorem automorphism_mul (φ ψ : MulAut G) (c : Class K G) :
    automorphism (φ * ψ) c = automorphism φ (automorphism ψ c) := by
  have h := classOf_eq_of_equiv _ _
    (pullEquiv φ (equivClassOf (pull ψ (representation K G c))))
  simpa only [automorphism, ← pull_mul] using h

instance : MulAction (MulAut G) (Class K G) where
  smul := automorphism
  one_smul := automorphism_one
  mul_smul := automorphism_mul

@[simp] theorem smul_eq_automorphism (φ : MulAut G) (c : Class K G) :
    φ • c = automorphism φ c := rfl

def automorphismPermutation (φ : MulAut G) : _root_.Equiv.Perm (Class K G) :=
  MulAction.toPerm φ

end Feit.SimpleRepresentationClasses
