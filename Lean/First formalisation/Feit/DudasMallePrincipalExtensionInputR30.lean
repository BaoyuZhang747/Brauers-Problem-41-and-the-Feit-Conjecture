import Feit.FixedGlobalBlockUniquenessR2
import Feit.CyclicExtensionCharacters
import Mathlib.GroupTheory.Sylow

/-! Dudas--Malle (2024), Lemma 4.2 and its proof, printed page 463.
The universal input uses genuine residue block idempotents and a sufficient
ordinary coefficient field. It has no inhabitant. Principal-block invariance
is derived below, separately from the published extension input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace Feit.DudasMallePrincipalExtensionInputR30
open ModularBlocks

variable {ell : ℕ} [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell)
  (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The genuine supporting block of the trivial ordinary character. -/
def PrincipalAt {G : Type} [Group G] [Finite G] (b : Block C.field G) : Prop :=
  ∃ t : Irr G, (∀ g, t g = 1) ∧ C.OrdinarySupportedAt F b t

/-- Automorphisms fix the actual principal block since they fix its trivial character. -/
theorem mapBlock_eq_of_principalAt {G : Type} [Group G] [Finite G]
    (hSerre : C.SerreLatticeIndependenceInput) (e : MulAut G)
    (b : Block C.field G) (hb : PrincipalAt C F b) : mapBlock e b = b := by
  obtain ⟨t, ht, hb⟩ := hb
  apply C.mapBlock_eq_of_ordinary_fixed F hSerre e b t hb
  intro g
  rw [ht, ht]

/-- Inverse pullback preserves support in this same principal block. -/
theorem ordinarySupportedAt_principal_pullback_iff {G : Type} [Group G] [Finite G]
    (hSerre : C.SerreLatticeIndependenceInput) (e : MulAut G)
    (b : Block C.field G) (hb : PrincipalAt C F b) (chi : Irr G) :
    C.OrdinarySupportedAt F b (VirtualFiberProduct.pullbackIrr e.symm chi) ↔
      C.OrdinarySupportedAt F b chi := by
  have he : blockGroupEquiv e b = b := mapBlock_eq_of_principalAt C F hSerre e b hb
  simpa only [he] using C.ordinarySupportedAt_groupEquiv_iff F hSerre e b chi

/-- Published existence, same value field, and uniqueness among extensions
in the principal block. Model availability prevents an arbitrary nonsplitting
number field from being silently used as an ordinary splitting field. -/
def Input : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F]
    (A : Type) [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (bN : Block C.field N) (bA : Block C.field A) (theta : Irr N)
    (D : Sylow ell N),
    (∀ chi : Irr A, ∃ d : ℕ, ∃ rho : Representation F A (Fin d → F),
      ∀ a, (rho.character a : ℂ) = chi a) →
    PrincipalAt C F bN → PrincipalAt C F bA →
    C.OrdinarySupportedAt F bN theta → IsCyclic (A ⧸ N) →
    ¬ ell ∣ N.index →
    (∀ a : A, ∃ n : N, ∃ c : A,
      c ∈ Subgroup.centralizer ((D : Subgroup N).map N.subtype : Set A) ∧
        a = (n : A) * c) →
    ∃ X : CharacterExtensions N theta,
      C.OrdinarySupportedAt F bA X.val ∧ X.val.field = theta.field ∧
      ∀ Y : CharacterExtensions N theta, C.OrdinarySupportedAt F bA Y.val → Y = X

end Feit.DudasMallePrincipalExtensionInputR30

#check Feit.DudasMallePrincipalExtensionInputR30.PrincipalAt
#check Feit.DudasMallePrincipalExtensionInputR30.mapBlock_eq_of_principalAt
#check Feit.DudasMallePrincipalExtensionInputR30.ordinarySupportedAt_principal_pullback_iff
#check Feit.DudasMallePrincipalExtensionInputR30.Input
