import Feit.WreathNormalization
import Mathlib.GroupTheory.Nilpotent

/-!
# The coordinate image of an actual wreath point stabilizer

The quotient of an actual subgroup embeds in the ambient quotient. A
coordinate homomorphism killing the given normal subgroup therefore has
nilpotent image when the ambient quotient is nilpotent. The preimage of the
coordinate quotient image is computed from the actual kernel containment.
-/

namespace Feit

variable {G H : Type*} [Group G] [Group H]

/-- The literal inclusion-induced map of subgroup quotients. -/
def subgroupQuotientToAmbient (N S : Subgroup G) [N.Normal] :
    S ⧸ N.subgroupOf S →* G ⧸ N :=
  QuotientGroup.lift (N.subgroupOf S)
    ((QuotientGroup.mk' N).comp S.subtype) (by
      intro s hs
      exact (QuotientGroup.eq_one_iff _).mpr hs)

@[simp] theorem subgroupQuotientToAmbient_mk (N S : Subgroup G) [N.Normal] (s : S) :
    subgroupQuotientToAmbient N S (QuotientGroup.mk' (N.subgroupOf S) s) =
      QuotientGroup.mk' N (s : G) := rfl

theorem subgroupQuotientToAmbient_injective (N S : Subgroup G) [N.Normal] :
    Function.Injective (subgroupQuotientToAmbient N S) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm ?_ bot_le
  intro z hz
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf S) z
  apply Subgroup.mem_bot.mpr
  apply (QuotientGroup.eq_one_iff _).mpr
  exact (QuotientGroup.eq_one_iff (s : G)).mp hz

/-- The subgroup quotient inherits nilpotence by its proved injection. -/
theorem nilpotent_subgroup_quotient (N S : Subgroup G) [N.Normal]
    [Group.IsNilpotent (G ⧸ N)] : Group.IsNilpotent (S ⧸ N.subgroupOf S) := by
  apply Subgroup.isNilpotent_of_ker_le_center (subgroupQuotientToAmbient N S)
  rw [MonoidHom.ker_eq_bot _ (subgroupQuotientToAmbient_injective N S)]
  exact bot_le

/-- An actual homomorphism killing the normal subgroup factors through the
subgroup quotient onto its literal range, so that range is nilpotent. -/
theorem nilpotent_range_of_kills_normal (N S : Subgroup G) [N.Normal]
    [Group.IsNilpotent (G ⧸ N)] (f : S →* H)
    (hkill : N.subgroupOf S ≤ f.ker) : Group.IsNilpotent f.range := by
  let := nilpotent_subgroup_quotient N S
  have hk : N.subgroupOf S ≤ f.rangeRestrict.ker := by
    intro s hs
    apply Subtype.ext
    exact hkill hs
  exact Group.nilpotent_of_surjective
    (QuotientGroup.lift (N.subgroupOf S) f.rangeRestrict hk)
    (QuotientGroup.lift_surjective_of_surjective _ _ f.rangeRestrict_surjective hk)

namespace PermutationWreathProduct

variable {A I Q : Type*} [Group A] [Group Q] {a : A →* Equiv.Perm I}
  (w : G →* PermutationWreathProduct H a) (i₀ : I)

/-- The actual first-coordinate image of the point stabilizer. -/
def coordinateImage : Subgroup H := (stabilizerComponent w i₀).range

/-- Its actual image in the prescribed quotient target. -/
def quotientCoordinateImage (q : H →* Q) : Subgroup Q :=
  (q.comp (stabilizerComponent w i₀)).range

theorem quotientCoordinateImage_eq_map (q : H →* Q) :
    quotientCoordinateImage w i₀ q = (coordinateImage w i₀).map q :=
  MonoidHom.range_comp _ _

/-- The preimage is exactly the actual component image once that image
contains the kernel. Surjectivity of q is not required for this equality. -/
theorem quotientCoordinateImage_comap (q : H →* Q)
    (hker : q.ker ≤ coordinateImage w i₀) :
    (quotientCoordinateImage w i₀ q).comap q = coordinateImage w i₀ := by
  rw [quotientCoordinateImage_eq_map]
  exact Subgroup.comap_map_eq_self hker

/-- Nilpotence of the actual projected point-stabilizer image, from a
kernel check on the normal subgroup and nilpotence of the ambient quotient. -/
theorem quotientCoordinateImage_nilpotent (N : Subgroup G) [N.Normal]
    [Group.IsNilpotent (G ⧸ N)] (q : H →* Q)
    (hkill : N.subgroupOf (pointStabilizer w i₀) ≤
      (q.comp (stabilizerComponent w i₀)).ker) :
    Group.IsNilpotent (quotientCoordinateImage w i₀ q) :=
  nilpotent_range_of_kills_normal N (pointStabilizer w i₀)
    (q.comp (stabilizerComponent w i₀)) hkill

/-- Source-shaped kernel check: the actual normal subgroup lies in the
point stabilizer and its coordinate images are killed by the quotient map. -/
theorem quotientCoordinateImage_nilpotent_of_normal_le (N : Subgroup G) [N.Normal]
    [Group.IsNilpotent (G ⧸ N)] (hNS : N ≤ pointStabilizer w i₀) (q : H →* Q)
    (hkill : ∀ n : N,
      q (stabilizerComponent w i₀ (Subgroup.inclusion hNS n)) = 1) :
    Group.IsNilpotent (quotientCoordinateImage w i₀ q) := by
  apply quotientCoordinateImage_nilpotent w i₀ N q
  intro s hs
  exact hkill ⟨s, hs⟩

/-- Transitive normalization lands in the same concrete subgroup whose
quotient image was shown nilpotent above. -/
theorem exists_normalizedHom_range_le_coordinateImage
    (htrans : ∀ i, ∃ g : G, a (w g).right i₀ = i) :
    ∃ u : I → H, (normalizedHom w u).range ≤ coefficientSubgroup (coordinateImage w i₀) :=
  exists_normalizedHom_range_le w i₀ htrans

end PermutationWreathProduct
end Feit
