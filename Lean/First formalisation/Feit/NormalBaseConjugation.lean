import Feit.MatchedAmbientConjugation
import Feit.QuotientTensorTransport
import Feit.NormalBaseInduction

/-!
# The common conjugation family in the actual normal-base products

The upper ambient group is `G = VZ`. The lower group is the image in `G`
of the actual matched action preimage in `V`, multiplied by `Z`. The lower
tensor system is transported through the explicit subgroup equivalence.
Centralization of the normal group supplies the common matrix returns;
there is no assumed return family or mixed fixedness premise.
-/

noncomputable section
namespace Feit.NormalBaseConjugation

open Feit.NormalInductionCriterion Feit.MatchedTensorSystems Feit.MatchedAmbientConjugation
open Feit.MatchedTensorCompositum Feit.MixedTensorFixedness Feit.ProjectiveCochains

section SubgroupIdentification

variable {G : Type*} [Group G] (V : Subgroup G) (U : Subgroup V) (Z : Subgroup G)

/-- Identify the lower subgroup inside its product with the original subgroup
of `V`. The ambient image is explicit. -/
def subgroupInProductEquiv :
    ((U.map V.subtype).subgroupOf (U.map V.subtype ⊔ Z)) ≃* U :=
  (Subgroup.subgroupOfEquivOfLe le_sup_left).trans
    (U.equivMapOfInjective V.subtype Subtype.val_injective).symm

@[simp] theorem subgroupInProductEquiv_coe
    (u : (U.map V.subtype).subgroupOf (U.map V.subtype ⊔ Z)) :
    (((subgroupInProductEquiv V U Z u : U) : V) : G) = ((u : ↥(U.map V.subtype ⊔ Z)) : G) := by
  have h := congrArg (fun x : U.map V.subtype => (x : G))
    ((U.equivMapOfInjective V.subtype Subtype.val_injective).apply_symm_apply
      (Subgroup.subgroupOfEquivOfLe le_sup_left u))
  exact h

@[simp] theorem subgroupInProductEquiv_symm_coe (u : U) :
    (((subgroupInProductEquiv V U Z).symm u : ↥(U.map V.subtype ⊔ Z)) : G) =
      ((u : V) : G) := rfl

end SubgroupIdentification

variable {G Ω : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "Uₐ" => Subgroup.map V.subtype (MatchedPullbackData.lowerSubgroup P c)
local notation "D" => (Uₐ ⊔ Z : Subgroup G)
local notation "Uᴰ" => Subgroup.subgroupOf Uₐ D

omit [Finite G] [V.Normal] in
theorem ambientLower_le : Uₐ ≤ V := by
  rintro g ⟨v, _, rfl⟩
  exact v.property

include e hc in
omit [Finite G] [V.Normal] in
theorem centralizer_inf_le_ambientLower :
    V ⊓ Subgroup.centralizer (N'.map V.subtype : Set G) ≤ Uₐ := by
  intro g hg
  let v : V := ⟨g, hg.1⟩
  refine ⟨v, MatchedPullbackData.centralizer_le_lower P e c hc ?_, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro n hn
  apply Subtype.ext
  exact Subgroup.mem_centralizer_iff.mp hg.2 _ ⟨n, hn, rfl⟩

variable (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G))

include e hc hZ in
omit [Finite G] [V.Normal] [Z.Normal] in
theorem intersection_le_ambientLower : V ⊓ Z ≤ Uₐ :=
  (inf_le_inf_left V hZ).trans (centralizer_inf_le_ambientLower V P e c hc)

include e hc hZ in
omit [Finite G] in
theorem ambientLower_normal : Uᴰ.Normal :=
  NormalBase.lower_subgroupOf_normal V Uₐ D (ambientLower_le V P c)
    (NormalBase.product_inf_eq Uₐ V Z (ambientLower_le V P c)
      (intersection_le_ambientLower V Z P e c hc hZ))

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (B : V ⧸ N' → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
  (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))

def lowerProductSystem :
    QuotientTensorSystem closureInclusion (factor P e c hc) B hB Uᴰ
      (N' ⊓ U : Subgroup V) (Fin P.lowerDimension) :=
  (lowerSystem P e c hc B hB hlower).pullbackEquiv (subgroupInProductEquiv V U Z)

/-- The actual same-lift return for every ambient `z` in the given
centralizing supplement. -/
def productDomainReturn (z : Z) :
    PairedDomainReturn (upperSystem P e c hc B hB hupper)
      (lowerProductSystem V Z P e c hc B hB hlower) :=
  (domainReturn P e c hc B hB hupper hlower (normalConjugation V (z : G))
    (normalConjugation_fixes V N' z (hZ z.property))).pullbackLower
      (subgroupInProductEquiv V U Z)

omit [Z.Normal] in
/-- Its upper automorphism is the literal ambient conjugation. -/
theorem productDomainReturn_upper (z : Z) :
    (productDomainReturn V Z P e c hc hZ B hB hupper hlower z).upperDomain =
      normalConjugation V (z : G) := rfl

/-- The transported lower automorphism is precisely conjugation in `UZ`,
not merely an abstract automorphism having the same quotient action. -/
theorem productDomainReturn_lower (z : Z) :
    (productDomainReturn V Z P e c hc hZ B hB hupper hlower z).lowerDomain =
      @normalConjugation D _ Uᴰ (ambientLower_normal V Z P e c hc hZ)
        (Subgroup.inclusion (show Z ≤ D from le_sup_right) z) := by
  ext x
  change (((subgroupInProductEquiv V U Z).symm
      (lowerAutomorphism P e c hc (normalConjugation V (z : G))
        (normalConjugation_fixes V N' z (hZ z.property))
        (subgroupInProductEquiv V U Z x)) : D) : G) =
    (z : G)⁻¹ * ((x : D) : G) * (z : G)
  rw [subgroupInProductEquiv_symm_coe, lowerAutomorphism_coe,
    normalConjugation_coe, subgroupInProductEquiv_coe]

/-- The source-shaped common-conjugator family, derived from the product
cover and centralization. Every return is constructed from the original
matched common lift and its scalar characters. -/
def conjugationFamily (hA : V ⊔ Z = ⊤) :
    letI : Uᴰ.Normal := ambientLower_normal V Z P e c hc hZ
    NormalBaseCompositum.ConjugationFamily (upperSystem P e c hc B hB hupper)
      (lowerProductSystem V Z P e c hc B hB hlower) Z := by
  letI : Uᴰ.Normal := ambientLower_normal V Z P e c hc hZ
  exact {
  upperMap := Z.subtype
  lowerMap := Subgroup.inclusion (show Z ≤ D from le_sup_right)
  upper_cover g := by
    have hg : g ∈ V ⊔ Z := by rw [hA]; trivial
    obtain ⟨v, hv, z, hz, hprod⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    exact ⟨⟨v, hv⟩, ⟨z, hz⟩, hprod.symm⟩
  lower_cover d := by
    obtain ⟨u, hu, z, hz, hprod⟩ := Subgroup.mem_sup_of_normal_right.mp d.property
    refine ⟨⟨⟨u, Subgroup.mem_sup_left hu⟩, hu⟩, ⟨z, hz⟩, ?_⟩
    exact Subtype.ext hprod.symm
  returns := productDomainReturn V Z P e c hc hZ B hB hupper hlower
  upper_conjugation := productDomainReturn_upper V Z P e c hc hZ B hB hupper hlower
  lower_conjugation := productDomainReturn_lower V Z P e c hc hZ B hB hupper hlower }

end Feit.NormalBaseConjugation
