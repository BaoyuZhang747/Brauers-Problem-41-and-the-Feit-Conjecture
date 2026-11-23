import Feit.CliffordHom
import Feit.CharacterTransport

/-!
# Restricting the fixed projective extension to intermediate groups

The operators below are literally the restrictions of the original operators.
The factor is pulled back along the actual quotient inclusion. Thus the same
projective extension can be used at every intermediate subgroup, without
choosing new common lifts or a new projective extension there.
-/

noncomputable section
namespace Feit.CliffordHom

variable {K V E : Type*} [Field K] [Group V] [AddCommGroup E] [Module K E]
variable (N J : Subgroup V) [N.Normal]

/-- The actual normal-group map for restriction to a subgroup. -/
def normalInclusionAt : N.subgroupOf J →* N where
  toFun n := ⟨((n : J) : V), n.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [N.Normal] in
theorem normalInclusionAt_surjective (hNJ : N ≤ J) :
    Function.Surjective (normalInclusionAt N J) := by
  intro n
  exact ⟨⟨⟨n, hNJ n.property⟩, n.property⟩, rfl⟩

/-- The literal quotient homomorphism J/(N ∩ J) → V/N. -/
def quotientInclusionAt : J ⧸ N.subgroupOf J →* V ⧸ N :=
  QuotientGroup.map (N.subgroupOf J) N J.subtype le_rfl

@[simp]
theorem quotientInclusionAt_mk (j : J) :
    quotientInclusionAt N J (QuotientGroup.mk' (N.subgroupOf J) j) =
      QuotientGroup.mk' N (j : V) := rfl

namespace Extension

variable {N} {ρ : Representation K N E} (P : Extension N ρ)

/-- Restrict the given projective operators, with the actual restricted normal
representation and quotient. No choice of representatives occurs. -/
def restrictTo (J : Subgroup V) :
    Extension (N.subgroupOf J) (ρ.comp (normalInclusionAt N J)) where
  projective j := P.projective (j : V)
  factor q r := P.factor (quotientInclusionAt N J q) (quotientInclusionAt N J r)
  normalized := by
    constructor
    · intro q
      simpa only [map_one] using P.normalized.1 (quotientInclusionAt N J q)
    · intro q
      simpa only [map_one] using P.normalized.2 (quotientInclusionAt N J q)
  mul j k x := P.mul (j : V) (k : V) x
  normal n x := P.normal (normalInclusionAt N J n) x

@[simp]
theorem restrictTo_projective (J : Subgroup V) (j : J) :
    (P.restrictTo J).projective j = P.projective (j : V) := rfl

@[simp]
theorem restrictTo_factor (J : Subgroup V) (q r : J ⧸ N.subgroupOf J) :
    (P.restrictTo J).factor q r =
      P.factor (quotientInclusionAt N J q) (quotientInclusionAt N J r) := rfl

end Extension

theorem restricted_normal_irreducible (ρ : Representation K N E)
    [Representation.IsIrreducible ρ] (hNJ : N ≤ J) :
    Representation.IsIrreducible (ρ.comp (normalInclusionAt N J)) :=
  (Feit.isIrreducible_comp_iff_of_surjective ρ (normalInclusionAt N J)
    (normalInclusionAt_surjective N J hNJ)).mpr inferInstance

end Feit.CliffordHom
