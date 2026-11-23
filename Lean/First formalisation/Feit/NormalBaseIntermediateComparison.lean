import Feit.NormalBaseIntermediateGeometry
import Feit.NormalizedMackeyRestriction

/-!
# Full centralizer comparison inside every intermediate product

The common group is the entire intersection of JZ with the ambient
centralizer of N. Covers and common preimages are derived from actual
subgroup inclusions, then the proved induction formula compares the two
normalized induced characters.
-/

noncomputable section
namespace Feit.NormalBaseIntermediate

open Feit.NormalBase

variable {G : Type*} [Group G] (V Z J L N : Subgroup G)
  [V.Normal] [Z.Normal] (hJV : J ≤ V) (hCJ : V ⊓ Z ≤ J)
  (hLJ : L ≤ J) (hCL : V ⊓ Z ≤ L)
  (hZ : Z ≤ Subgroup.centralizer (N : Set G))
  (hD : J ⊓ Subgroup.centralizer (N : Set G) ≤ L)

abbrev commonCentralizer : Subgroup G := (J ⊔ Z) ⊓ Subgroup.centralizer (N : Set G)

include hZ hD in
omit [V.Normal] in
theorem commonCentralizer_le_lower : commonCentralizer Z J N ≤ L ⊔ Z := by
  rw [commonCentralizer, product_inf_centralizer_eq J Z N hZ]
  exact sup_le_sup_right hD Z

def centralizerUpper : commonCentralizer Z J N →* ambient Z J :=
  Subgroup.inclusion inf_le_left

def centralizerLower : commonCentralizer Z J N →* ambient Z L :=
  Subgroup.inclusion (commonCentralizer_le_lower Z J L N hZ hD)

include hZ in
omit [V.Normal] in
theorem centralizerUpper_cover : ∀ a : ambient Z J,
    ∃ j : upper Z J, ∃ t : commonCentralizer Z J N,
      a = (j : ambient Z J) * centralizerUpper Z J N t := by
  intro a
  obtain ⟨j, hj, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp a.property
  exact ⟨⟨⟨j, Subgroup.mem_sup_left hj⟩, hj⟩,
    ⟨z, Subgroup.mem_sup_right hz, hZ hz⟩, Subtype.ext he.symm⟩

omit [V.Normal] in
theorem centralizerLower_cover : ∀ a : ambient Z L,
    ∃ l : upper Z L, ∃ t : commonCentralizer Z J N,
      a = (l : ambient Z L) * centralizerLower Z J L N hZ hD t := by
  intro a
  obtain ⟨l, hl, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp a.property
  exact ⟨⟨⟨l, Subgroup.mem_sup_left hl⟩, hl⟩,
    ⟨z, Subgroup.mem_sup_right hz, hZ hz⟩, Subtype.ext he.symm⟩

include hLJ in
omit [V.Normal] in
theorem centralizer_common_preimage :
    (upper Z J).comap (centralizerUpper Z J N) =
      (upper Z L).comap (centralizerLower Z J L N hZ hD) := by
  ext t
  change (t : G) ∈ J ↔ (t : G) ∈ L
  exact ⟨fun ht => hD ⟨ht, t.property.2⟩, fun ht => hLJ ht⟩

include hJV hCJ hLJ hCL in
/-- The complete normalized restriction on C_(JZ)(N), represented inside
the original ambient group. Both induced representations may be any actual
ordinary irreducibles with the indicated literal induction traces. -/
theorem normalized_induced [Finite G]
    (ξ : OrdinaryIrreducibleCharacter J) (β : OrdinaryIrreducibleCharacter L)
    (hnormalized : ∀ d : (J ⊓ Subgroup.centralizer (N : Set G) : Subgroup G),
      ξ.character ⟨(d : G), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : G), hD d.property⟩ / (β.degree : ℂ))
    (Ξ : OrdinaryIrreducibleCharacter (ambient Z J))
    (Ψ : OrdinaryIrreducibleCharacter (ambient Z L))
    (hΞ : Ξ.character = inducedCharacterFunction (upper Z J) (upperCharacter Z J ξ).character)
    (hΨ : Ψ.character = inducedCharacterFunction (upper Z L) (upperCharacter Z L β).character)
    (t : commonCentralizer Z J N) :
    Ξ.character (centralizerUpper Z J N t) / (Ξ.degree : ℂ) =
      Ψ.character (centralizerLower Z J L N hZ hD t) / (Ψ.degree : ℂ) := by
  let : (upper Z J).Normal := upper_normal V Z J hJV hCJ
  let : (upper Z L).Normal := upper_normal V Z L (hLJ.trans hJV) hCL
  apply NormalizedMackeyRestriction.normalized_ordinary_restrictions_eq
    (upper Z J) (centralizerUpper Z J N)
    (upper Z L) (centralizerLower Z J L N hZ hD)
    (centralizerUpper_cover Z J N hZ) (centralizerLower_cover Z J L N hZ hD)
    (centralizer_common_preimage Z J L N hLJ hZ hD)
    (upperCharacter Z J ξ) (upperCharacter Z L β) ?_ Ξ Ψ hΞ hΨ t
  intro x hxJ hxL
  exact hnormalized ⟨(x : G), hxJ, x.property.2⟩

end Feit.NormalBaseIntermediate
