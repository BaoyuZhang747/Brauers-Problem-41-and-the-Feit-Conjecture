import Feit.CyclotomicCharacterDescent
import Feit.CyclotomicScalarDescent
import Feit.MatchedQuotientGroups

/-!
# Actual ordinary characters and scalars after a matched-pair quotient

The upper and lower coefficient representations descend on their original
coordinate spaces. Their prescribed ordinary characters descend along the
actual normal and intersection image maps. Kernel containment is derived
from the coefficient affordances, and both value fields are preserved.
-/

noncomputable section
namespace Feit.CyclotomicQuotientData

open MatchedQuotientGroups

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)
  (W : Subgroup Ω) [W.Normal]

abbrev quotientMap : Ω →* Ω ⧸ W := QuotientGroup.mk' W
abbrev normalImage : Subgroup (Ω ⧸ W) := N.map (quotientMap W)
abbrev lowerImage : Subgroup (Ω ⧸ W) := H.map (quotientMap W)

variable (hR : W ≤ P.upper.ker)
  (hS : W.subgroupOf H ≤ P.lower.ker)

/-- The actual upper coefficient representation on the quotient. -/
def upper : Representation cyclotomicClosure (Ω ⧸ W)
    (Fin P.upperDimension → cyclotomicClosure) :=
  RepresentationSurjectiveDescent.descend (quotientMap W)
    (QuotientGroup.mk'_surjective W) P.upper (by simpa using hR)

/-- The actual lower representation on the image subgroup, not a replacement group. -/
def lower : Representation cyclotomicClosure (lowerImage (H := H) W)
    (Fin P.lowerDimension → cyclotomicClosure) :=
  RepresentationSurjectiveDescent.descend (imageMap (quotientMap W) H)
    (imageMap_surjective _ _) P.lower (by
      rw [quotient_imageMap_ker]
      exact hS)

@[simp] theorem upper_mk (g : Ω) :
    upper P W hR (quotientMap W g) = P.upper g :=
  RepresentationSurjectiveDescent.descend_apply _ _ _ _ g

@[simp] theorem lower_image (h : H) :
    lower P W hS (imageMap (quotientMap W) H h) = P.lower h :=
  RepresentationSurjectiveDescent.descend_apply _ _ _ _ h

include hR in
theorem normal_kernel :
    (imageMap (quotientMap W) N).ker ≤ (P.upper.comp N.subtype).ker :=
  imageMap_ker_le_restriction _ _ P.upper (by simpa using hR)

include hS in
theorem intersection_kernel :
    (intersectionImageMap (quotientMap W) N H).ker ≤
      (P.lower.comp (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right))).ker :=
  intersectionImageMap_ker_le_lower _ _ _ P.lower (by
    rw [quotient_imageMap_ker]
    exact hS)

/-- The prescribed normal irreducible descends using its actual affording matrices. -/
def theta : OrdinaryIrreducibleCharacter (normalImage (N := N) W) :=
  CyclotomicCharacterDescent.descend (imageMap (quotientMap W) N)
    (imageMap_surjective _ _) θ (P.upper.comp N.subtype)
    P.upper_affords (normal_kernel P W hR)

/-- The prescribed lower normal irreducible on the genuine image intersection. -/
def alpha (hWH : W ≤ H) :
    OrdinaryIrreducibleCharacter (normalImage (N := N) W ⊓ lowerImage (H := H) W :
      Subgroup (Ω ⧸ W)) :=
  CyclotomicCharacterDescent.descend (intersectionImageMap (quotientMap W) N H)
    (intersectionImageMap_surjective _ _ _ (by simpa using hWH)) P.alpha
    (P.lower.comp (Subgroup.inclusion (show N ⊓ H ≤ H from inf_le_right)))
    P.lower_affords (intersection_kernel P W hS)

@[simp] theorem theta_character_image (n : N) :
    (theta P W hR).character (imageMap (quotientMap W) N n) = θ.character n :=
  θ.descend_character_apply _ _ _ n

@[simp] theorem alpha_character_image (hWH : W ≤ H) (m : (N ⊓ H : Subgroup Ω)) :
    (alpha P W hS hWH).character (intersectionImageMap (quotientMap W) N H m) =
      P.alpha.character m :=
  P.alpha.descend_character_apply _ _ _ m

theorem upper_affords (n : normalImage (N := N) W) :
    ((upper P W hR).character (n : Ω ⧸ W) : ℂ) = (theta P W hR).character n := by
  obtain ⟨n, rfl⟩ := imageMap_surjective (quotientMap W) N n
  rw [theta_character_image]
  change (LinearMap.trace cyclotomicClosure _
    (upper P W hR (quotientMap W (n : Ω))) : ℂ) = _
  rw [upper_mk]
  exact P.upper_affords n

theorem lower_affords (hWH : W ≤ H)
    (m : (normalImage (N := N) W ⊓ lowerImage (H := H) W : Subgroup (Ω ⧸ W))) :
    ((lower P W hS).character ⟨(m : Ω ⧸ W), m.property.2⟩ : ℂ) =
      (alpha P W hS hWH).character m := by
  obtain ⟨m, rfl⟩ := intersectionImageMap_surjective (quotientMap W) N H
    (by simpa using hWH) m
  rw [alpha_character_image]
  change (LinearMap.trace cyclotomicClosure _
    (lower P W hS (imageMap (quotientMap W) H ⟨(m : Ω), m.property.2⟩)) : ℂ) = _
  rw [lower_image]
  exact P.lower_affords m

@[simp] theorem theta_field : (theta P W hR).field = θ.field :=
  θ.descend_field _ _ _

@[simp] theorem alpha_field (hWH : W ≤ H) :
    (alpha P W hS hWH).field = P.alpha.field :=
  P.alpha.descend_field _ _ _

include hR in
/-- The common scalar is trivial on the actual centralizer-map kernel. -/
theorem scalar_kernel :
    (centralizerImageMap (quotientMap W) N).ker ≤ P.scalarCharacter.ker := by
  apply (quotient_centralizer_kernel_le_iff N W P.scalarCharacter).mpr
  intro d hd
  exact P.scalarCharacter_eq_one_of_upper_kernel d (hR hd)

variable [Group.IsPerfect N] (hWC : W ≤ Subgroup.centralizer (N : Set Ω))

/-- The scalar homomorphism on the complete quotient centralizer. -/
def scalarCharacter : Subgroup.centralizer (normalImage (N := N) W : Set (Ω ⧸ W)) →*
    cyclotomicClosureˣ :=
  ScalarCharacterDescent.character (centralizerImageMap (quotientMap W) N)
    (centralizerImageMap_surjective_of_perfect N W hWC) P.scalarCharacter
    (scalar_kernel P W hR)

@[simp] theorem scalarCharacter_image (d : Subgroup.centralizer (N : Set Ω)) :
    scalarCharacter P W hR hWC (centralizerImageMap (quotientMap W) N d) =
      P.scalarCharacter d :=
  ScalarCharacterDescent.character_apply _ _ _ _ d

theorem upper_scalar
    (d : Subgroup.centralizer (normalImage (N := N) W : Set (Ω ⧸ W)))
    (v : Fin P.upperDimension → cyclotomicClosure) :
    upper P W hR (d : Ω ⧸ W) v = (scalarCharacter P W hR hWC d : cyclotomicClosure) • v := by
  obtain ⟨d, rfl⟩ := centralizerImageMap_surjective_of_perfect N W hWC d
  rw [scalarCharacter_image]
  change upper P W hR (quotientMap W (d : Ω)) v = _
  rw [upper_mk]
  exact P.upper_scalar d v

theorem lower_scalar
    (hD : Subgroup.centralizer (normalImage (N := N) W : Set (Ω ⧸ W)) ≤
      lowerImage (H := H) W)
    (d : Subgroup.centralizer (normalImage (N := N) W : Set (Ω ⧸ W)))
    (v : Fin P.lowerDimension → cyclotomicClosure) :
    lower P W hS ⟨(d : Ω ⧸ W), hD d.property⟩ v =
      (scalarCharacter P W hR hWC d : cyclotomicClosure) • v := by
  obtain ⟨d, rfl⟩ := centralizerImageMap_surjective_of_perfect N W hWC d
  rw [scalarCharacter_image]
  change lower P W hS (imageMap (quotientMap W) H
    ⟨(d : Ω), P.geometry.centralizer_le d.property⟩) v = _
  rw [lower_image]
  exact P.lower_scalar d v

end Feit.CyclotomicQuotientData
