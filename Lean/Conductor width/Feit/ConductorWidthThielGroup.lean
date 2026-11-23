import Feit.ConductorWidthMonomialNormalForm
import Feit.ConductorWidthInvolutions
import Feit.OrdinaryCoordinates

/-! Thiel's original monomial model is indexed by the square-one units A,
not by all units. Only the original generators X, D_epsilon, and P_b are
included. The actual representation is irreducible by diagonal separation
and the regular permutation action. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.Thiel
open Monomial

variable (m : ℕ) [NeZero m]
abbrev Index := twoTorsion ((ZMod m)ˣ)
abbrev Sign := Index m →* QuadraticSigns
abbrev Ambient := PermutationWreathProduct (Coefficient m) (regularAction (Index m))

def X : Ambient m := PermutationWreathProduct.baseEmbedding
  (fun a : Index m => cyclotomicRoot m ^ (a.val : ZMod m).val)

def D (ε : Sign m) : Ambient m :=
  PermutationWreathProduct.baseEmbedding (fun a => signInclusion m (ε a))

def P (b : Index m) : Ambient m := PermutationWreathProduct.permutationEmbedding b

def generators : Set (Ambient m) :=
  {x | x = X m ∨ (∃ ε : Sign m, x = D m ε) ∨ ∃ b : Index m, x = P m b}

def group : Subgroup (Ambient m) := Subgroup.closure (generators m)

theorem X_mem : X m ∈ group m := Subgroup.subset_closure (Or.inl rfl)
theorem D_mem (ε : Sign m) : D m ε ∈ group m :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨ε, rfl⟩))
theorem P_mem (b : Index m) : P m b ∈ group m :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨b, rfl⟩))

def representation : Representation ℂ (group m) (Index m → ℂ) :=
  (Monomial.representation (regularAction (Index m)) (coefficient m)).comp (group m).subtype

local instance indexFintype : Fintype (Index m) := Fintype.ofFinite _

theorem representation_irreducible : Representation.IsIrreducible (representation m) := by
  letI : NeZero (Nat.card (group m) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  apply irreducible_of_diagonal_separation (D := Unit) (representation m)
    (fun _ => ⟨X m, X_mem m⟩)
    (fun _ a => ((coefficient m (cyclotomicRoot m) : ℂˣ) : ℂ) ^ (a.val : ZMod m).val)
  · intro d v a
    simp [representation, X, coefficient, Equiv.Perm.one_def]
  · intro a b hab
    exact ⟨(), fun he => hab (Subtype.ext (cyclotomicWeight_injective m he))⟩
  · intro a b
    refine ⟨⟨P m (b * a⁻¹), P_mem m _⟩, ?_⟩
    change Monomial.representation (regularAction (Index m)) (coefficient m)
      (PermutationWreathProduct.permutationEmbedding (b * a⁻¹)) (Pi.single a 1) = _
    simpa [mul_assoc] using representation_permutation_single
      (regularAction (Index m)) (coefficient m) (b * a⁻¹) a

def ordinary : OrdinaryIrreducibleCharacter (group m) :=
  OrdinaryIrreducibleCharacter.ofRepresentation (representation m) (representation_irreducible m)

@[simp] theorem ordinary_character : (ordinary m).character = (representation m).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

end Feit.ConductorWidth.Thiel
