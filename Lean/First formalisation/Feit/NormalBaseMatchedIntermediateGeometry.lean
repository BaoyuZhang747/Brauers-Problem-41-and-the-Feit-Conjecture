import Feit.MatchedIntermediateInducedField
import Feit.NormalBaseIntermediateComparison

/-!
# The fixed matched correspondence inside the original ambient group

The subgroup images, exact original index, and normalized values are
transported without changing the character bijection at J.
-/

noncomputable section
namespace Feit.NormalBaseMatchedIntermediate

open Feit.NormalBaseConjugation Feit.MatchedIntermediateConjugationFamily

variable {G Ω : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V)

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "L" => (J ⊓ U : Subgroup V)
local notation "Jₐ" => Subgroup.map V.subtype J
local notation "Lₐ" => Subgroup.map V.subtype (J ⊓ MatchedPullbackData.lowerSubgroup P c)
local notation "Nₐ" => N'.map V.subtype

def ambientCharacter (K : Subgroup V) (χ : OrdinaryIrreducibleCharacter K) :
    OrdinaryIrreducibleCharacter (K.map V.subtype) :=
  χ.pullbackOfEquiv (K.equivMapOfInjective V.subtype Subtype.val_injective).symm

omit [Finite G] [V.Normal] [Z.Normal] in
theorem ambientCharacter_apply (K : Subgroup V) (χ : OrdinaryIrreducibleCharacter K) (x : K) :
    (ambientCharacter V K χ).character
      (K.equivMapOfInjective V.subtype Subtype.val_injective x) = χ.character x := by
  change χ.character ((K.equivMapOfInjective V.subtype Subtype.val_injective).symm
    (K.equivMapOfInjective V.subtype Subtype.val_injective x)) = _
  rw [MulEquiv.symm_apply_apply]

include e hc in
omit [Finite G] [V.Normal] [Z.Normal] in
theorem centralizer_le_lower_image : Jₐ ⊓ Subgroup.centralizer (Nₐ : Set G) ≤ Lₐ := by
  rintro g ⟨⟨v, hvJ, rfl⟩, hvC⟩
  refine ⟨v, ⟨hvJ, MatchedPullbackData.centralizer_le_lower P e c hc ?_⟩, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro n hn
  apply Subtype.ext
  exact Subgroup.mem_centralizer_iff.mp hvC _ ⟨n, hn, rfl⟩

variable (hCJ : V ⊓ Z ≤ J.map V.subtype)
  (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G))

include e hc hCJ hZ in
theorem central_le_lower_image : V ⊓ Z ≤ Lₐ := by
  intro x hx
  exact centralizer_le_lower_image V P e c hc J ⟨hCJ hx, hZ hx.2⟩

include e hc hCJ hZ in
/-- The intermediate product index is the original matched index |N:M|. -/
theorem product_index (hNJ : N' ≤ J) :
    (Lₐ ⊔ Z).relIndex (Jₐ ⊔ Z) = (N ⊓ H).relIndex N := by
  have hLJ : Lₐ ≤ Jₐ := Subgroup.map_mono inf_le_left
  have hC : Jₐ ⊓ Z ≤ Lₐ :=
    (inf_le_inf_right Z (image_le V J)).trans (central_le_lower_image V Z P e c hc J hCJ hZ)
  rw [NormalBase.product_relIndex_eq Lₐ Jₐ Z hLJ hC,
    Subgroup.relIndex_map_map_of_injective L J Subtype.val_injective]
  exact MatchedPullbackData.intermediate_index P e c hc J hNJ

include e hc hCJ hZ in
theorem product_index_gt_one (hNJ : N' ≤ J) : 1 < (Lₐ ⊔ Z).relIndex (Jₐ ⊔ Z) := by
  rw [product_index V Z P e c hc J hCJ hZ hNJ]
  rw [← MatchedPullbackData.intermediate_index P e c hc J hNJ]
  exact MatchedPullbackData.intermediate_index_gt_one P e c hc J hNJ

include e hc in
omit [Finite G] [V.Normal] [Z.Normal] in
theorem normalized_ambient
    (ξ : OrdinaryIrreducibleCharacter J) (β : OrdinaryIrreducibleCharacter L)
    (hnormalized : ∀ u : L, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
      ξ.character ⟨(u : V), u.property.1⟩ / ξ.character 1 = β.character u / β.character 1) :
    ∀ d : (Jₐ ⊓ Subgroup.centralizer (Nₐ : Set G) : Subgroup G),
      (ambientCharacter V J ξ).character ⟨(d : G), d.property.1⟩ / (ξ.degree : ℂ) =
        (ambientCharacter V L β).character
          ⟨(d : G), centralizer_le_lower_image V P e c hc J d.property⟩ / (β.degree : ℂ) := by
  intro d
  let E := (L).equivMapOfInjective V.subtype Subtype.val_injective
  let u : L := E.symm ⟨(d : G), centralizer_le_lower_image V P e c hc J d.property⟩
  have hu : ((u : V) : G) = (d : G) :=
    congrArg (fun x : Lₐ => (x : G)) (E.apply_symm_apply _)
  have huC : (u : V) ∈ Subgroup.centralizer (N' : Set V) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro n hn
    apply Subtype.ext
    change (n : G) * ((u : V) : G) = ((u : V) : G) * (n : G)
    rw [hu]
    exact Subgroup.mem_centralizer_iff.mp d.property.2 _ ⟨n, hn, rfl⟩
  have huJ : J.equivMapOfInjective V.subtype Subtype.val_injective
      ⟨(u : V), u.property.1⟩ = ⟨(d : G), d.property.1⟩ := Subtype.ext hu
  rw [← huJ, ambientCharacter_apply]
  change ξ.character ⟨(u : V), u.property.1⟩ / (ξ.degree : ℂ) =
    β.character u / (β.degree : ℂ)
  simpa only [ξ.character_one, β.character_one] using hnormalized u huC

end Feit.NormalBaseMatchedIntermediate
