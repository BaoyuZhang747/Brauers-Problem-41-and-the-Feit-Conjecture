import Feit.VirtualInflation
import Feit.ComponentQuotientDescent

/-!
# Actual deflation of an integral virtual character

The kernel condition is representation-theoretic on every irreducible with
nonzero signed coefficient. It constructs a genuine virtual character of the
quotient, whose actual inflation is the original virtual character. In
particular this is stronger than merely equating virtual character values
on the kernel with the virtual degree, which would not justify deflation.
-/

noncomputable section
open scoped BigOperators
namespace Feit.VirtualCharacter

variable {G H : Type*} [Group G] [Group H]
  (π : G →* H) (hπ : Function.Surjective π)

def descendIrr (χ : Irr G) (hχ : π.ker ≤ χ.realization.representation.ker) : Irr H :=
  Irr.ofOrdinary (χ.realization.descend π hπ hχ)

@[simp] theorem inflateIrr_descendIrr (χ : Irr G)
    (hχ : π.ker ≤ χ.realization.representation.ker) :
    inflateIrr π hπ (descendIrr π hπ χ hχ) = χ := by
  apply Irr.ext
  intro g
  rw [inflateIrr_apply]
  change (χ.realization.descend π hπ hχ).character (π g) = χ g
  rw [OrdinaryIrreducibleCharacter.descend_character_apply]
  exact congrFun χ.realization_character g

/-- All supported irreducible summands, including those with negative
coefficients, genuinely factor through the specified quotient. -/
def KernelActsTrivially (V : VirtualCharacter G) : Prop :=
  ∀ χ ∈ V.support, π.ker ≤ χ.realization.representation.ker

def deflate (V : VirtualCharacter G) (hV : KernelActsTrivially π V) : VirtualCharacter H :=
  V.support.attach.sum (fun χ => Finsupp.single
    (descendIrr π hπ χ.val (hV χ.val χ.property)) (V χ.val))

@[simp] theorem inflate_deflate (V : VirtualCharacter G) (hV : KernelActsTrivially π V) :
    inflate π hπ (deflate π hπ V hV) = V := by
  classical
  simp only [deflate, inflate, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    inflateIrr_descendIrr]
  calc
    _ = ∑ χ ∈ V.support, Finsupp.single χ (V χ) :=
      Finset.sum_attach V.support (fun χ : Irr G => Finsupp.single χ (V χ))
    _ = V := Finsupp.sum_single V

theorem deflate_character (V : VirtualCharacter G) (hV : KernelActsTrivially π V) (g : G) :
    character (deflate π hπ V hV) (π g) = character V g := by
  rw [← character_inflate π hπ, inflate_deflate]

/-- The source virtual character, as a literal signed sum on the original
group, supplies an actual virtual quotient character with no descent premise. -/
theorem exists_deflation (V : VirtualCharacter G) (hV : KernelActsTrivially π V) :
    ∃ W : VirtualCharacter H, inflate π hπ W = V :=
  ⟨deflate π hπ V hV, inflate_deflate π hπ V hV⟩

end Feit.VirtualCharacter
