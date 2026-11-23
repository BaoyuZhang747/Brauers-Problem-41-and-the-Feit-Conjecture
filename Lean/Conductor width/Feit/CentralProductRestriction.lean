import Feit.CentralCharacter
import Feit.PerfectCentralExtension

/-!
# Restriction across a central product

If a group is the product of a subgroup and scalar operators, restriction
does not change invariant subspaces. For an ordinary irreducible character
the central factor acts by its actual central character. This constructs
the irreducible restriction used in `red:primitive`, and proves that a
faithful central character remains faithful on the restricted group.
-/

noncomputable section
namespace Feit

section InvariantSubspaces

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Scalar factors do not change the actual lattice of invariant subspaces. -/
def subrepresentationCentralProductOrderIso
    (R : Representation K G V) (N C : Subgroup G)
    (factor : ∀ g : G, ∃ n : N, ∃ c : C, g = (n : G) * (c : G))
    (scalar : ∀ c : C, ∃ a : K, R (c : G) = a • (1 : Module.End K V)) :
    Subrepresentation R ≃o Subrepresentation (R.comp N.subtype) where
  toFun S := ⟨S.toSubmodule, fun n => S.apply_mem_toSubmodule n⟩
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g := by
        obtain ⟨n, c, rfl⟩ := factor g
        obtain ⟨a, ha⟩ := scalar c
        intro v hv
        rw [map_mul, ha]
        change R (n : G) (a • v) ∈ S.toSubmodule
        exact S.apply_mem_toSubmodule n (S.toSubmodule.smul_mem a hv) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem isIrreducible_restriction_of_scalar_product
    (R : Representation K G V) (N C : Subgroup G)
    (factor : ∀ g : G, ∃ n : N, ∃ c : C, g = (n : G) * (c : G))
    (scalar : ∀ c : C, ∃ a : K, R (c : G) = a • (1 : Module.End K V))
    (hR : Representation.IsIrreducible R) :
    Representation.IsIrreducible (R.comp N.subtype) :=
  (subrepresentationCentralProductOrderIso R N C factor scalar).isSimpleOrder_iff.mp hR

end InvariantSubspaces

namespace CentralProductRestriction

variable {G : Type*} [Group G] (N C : Subgroup G)
  (factor : ∀ g : G, ∃ n : N, ∃ c : C, g = (n : G) * (c : G))
  (hcentral : C ≤ Subgroup.center G)

/-- The actual center of the subgroup lies in the center of the full product. -/
def centerInclusion : Subgroup.center N →* Subgroup.center G where
  toFun z := ⟨(z.val : G), by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨n, c, rfl⟩ := factor g
    have hn : (n : G) * (z.val : G) = (z.val : G) * (n : G) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property n)
    have hc := Subgroup.mem_center_iff.mp (hcentral c.property) (z.val : G)
    calc
      (n : G) * (c : G) * (z.val : G) = (n : G) * ((z.val : G) * (c : G)) := by
        rw [mul_assoc, ← hc]
      _ = (z.val : G) * ((n : G) * (c : G)) := by rw [← mul_assoc, hn, mul_assoc]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem centerInclusion_injective : Function.Injective (centerInclusion N C factor hcentral) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : Subgroup.center G => (z : G)) h

/-- The original coordinate representation restricted to the subgroup is
irreducible; no replacement representation or irreducibility premise is used. -/
def character (χ : OrdinaryIrreducibleCharacter G) : OrdinaryIrreducibleCharacter N where
  dimension := χ.dimension
  representation := χ.representation.comp N.subtype
  irreducible := isIrreducible_restriction_of_scalar_product χ.representation N C factor
    (fun c => ⟨(χ.centralCharacter ⟨c, hcentral c.property⟩ : ℂ),
      χ.representation_center ⟨c, hcentral c.property⟩⟩) χ.irreducible

@[simp] theorem character_apply (χ : OrdinaryIrreducibleCharacter G) (n : N) :
    (character N C factor hcentral χ).character n = χ.character (n : G) := rfl

@[simp] theorem character_degree (χ : OrdinaryIrreducibleCharacter G) :
    (character N C factor hcentral χ).degree = χ.degree := rfl

theorem character_field_le (χ : OrdinaryIrreducibleCharacter G) :
    (character N C factor hcentral χ).field ≤ χ.field := by
  apply characterField_le_iff.mpr
  intro n
  exact mem_characterField χ.character (n : G)

/-- The central character is the literal restriction through the derived
inclusion of centers. -/
theorem centralCharacter_eq (χ : OrdinaryIrreducibleCharacter G) :
    (character N C factor hcentral χ).centralCharacter =
      χ.centralCharacter.comp (centerInclusion N C factor hcentral) := by
  apply OrdinaryIrreducibleCharacter.centralCharacter_eq_of_scalar_action
  intro z
  exact χ.representation_center (centerInclusion N C factor hcentral z)

theorem centralCharacter_injective (χ : OrdinaryIrreducibleCharacter G)
    (hχ : Function.Injective χ.centralCharacter) :
    Function.Injective (character N C factor hcentral χ).centralCharacter := by
  rw [centralCharacter_eq]
  exact hχ.comp (centerInclusion_injective N C factor hcentral)

end CentralProductRestriction
end Feit
