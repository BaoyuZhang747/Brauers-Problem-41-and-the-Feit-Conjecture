import Feit.MatchedIntermediateAmbientConjugation
import Feit.NormalBaseConjugation
import Feit.NormalBaseIntermediateGeometry

/-!
# The fixed-pair common conjugation family in every JZ

The two acting groups are the actual upper subgroup in JZ and the actual
lower subgroup in (J ∩ U)Z. Explicit equivalences transport the already fixed
intermediate matrix systems. Normality, product covers, and both ambient
conjugation equations are derived. The common lift and cochain remain those
chosen once on V.
-/

noncomputable section

namespace Feit.MixedTensorFixedness.PairedDomainReturn

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum

variable {K Q κ : Type*} [Field K] [Group Q] [Fintype κ] [DecidableEq κ]
  {τ : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}
  {G G' H H' N M ι ν : Type*}
  [Group G] [Finite G] [Group G'] [Finite G']
  [Group H] [Finite H] [Group H'] [Finite H']
  [Monoid N] [Monoid M] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {S : QuotientTensorSystem τ f B hB G N ι}
  {T : QuotientTensorSystem τ f B hB H M ν}

/-- Transport both acting groups while retaining one quotient action and
one literal scalar cochain. -/
def pullbackBoth (R : PairedDomainReturn S T) (eG : G' ≃* G) (eH : H' ≃* H) :
    PairedDomainReturn (S.pullbackEquiv eG) (T.pullbackEquiv eH) where
  quotientAction := R.quotientAction
  cochain := R.cochain
  cochain_one := R.cochain_one
  upperDomain := (eG.trans R.upperDomain).trans eG.symm
  lowerDomain := (eH.trans R.lowerDomain).trans eH.symm
  upper_quotient g := by
    change S.quotient (eG (eG.symm (R.upperDomain (eG g)))) =
      R.quotientAction (S.quotient (eG g))
    rw [eG.apply_symm_apply]
    exact R.upper_quotient (eG g)
  lower_quotient h := by
    change T.quotient (eH (eH.symm (R.lowerDomain (eH h)))) =
      R.quotientAction (T.quotient (eH h))
    rw [eH.apply_symm_apply]
    exact R.lower_quotient (eH h)
  upper_normal n := by
    change eG.symm (R.upperDomain (eG (eG.symm (S.normalEmbedding n)))) =
      eG.symm (S.normalEmbedding n)
    rw [eG.apply_symm_apply, R.upper_normal]
  lower_normal m := by
    change eH.symm (R.lowerDomain (eH (eH.symm (T.normalEmbedding m)))) =
      eH.symm (T.normalEmbedding m)
    rw [eH.apply_symm_apply, R.lower_normal]
  upper_return g := by
    change (S.projective (eG (eG.symm (R.upperDomain (eG g)))) : Matrix ι ι K) =
      (R.cochain (S.quotient (eG g)) : K) • (S.projective (eG g) : Matrix ι ι K)
    rw [eG.apply_symm_apply]
    exact R.upper_return (eG g)
  lower_return h := by
    change (T.projective (eH (eH.symm (R.lowerDomain (eH h)))) : Matrix ν ν K) =
      (R.cochain (T.quotient (eH h)) : K) • (T.projective (eH h) : Matrix ν ν K)
    rw [eH.apply_symm_apply]
    exact R.lower_return (eH h)

end Feit.MixedTensorFixedness.PairedDomainReturn

namespace Feit.MatchedIntermediateConjugationFamily

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum Feit.MixedTensorFixedness
open Feit.NormalInductionCriterion Feit.NormalBaseConjugation

variable {G Ω : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V)

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "Jₐ" => Subgroup.map V.subtype J
local notation "Lₐ" => Subgroup.map V.subtype (J ⊓ U : Subgroup V)
local notation "Aⱼ" => (Jₐ ⊔ Z : Subgroup G)
local notation "Dⱼ" => (Lₐ ⊔ Z : Subgroup G)
local notation "Jᴬ" => Subgroup.subgroupOf Jₐ Aⱼ
local notation "Lᴰ" => Subgroup.subgroupOf Lₐ Dⱼ

omit [Finite G] [V.Normal] in
theorem image_le (K : Subgroup V) : K.map V.subtype ≤ V := by
  rintro g ⟨v, _, rfl⟩
  exact v.property

omit [Finite G] [V.Normal] in
theorem mem_image_iff (K : Subgroup V) (v : V) :
    (v : G) ∈ K.map V.subtype ↔ v ∈ K := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact (Subtype.ext h : w = v) ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

omit [Finite G] in
theorem upper_normal (hCJ : V ⊓ Z ≤ J.map V.subtype) :
    ((J.map V.subtype).subgroupOf (J.map V.subtype ⊔ Z)).Normal :=
  NormalBaseIntermediate.upper_normal V Z Jₐ (image_le V J) hCJ

include e hc in
omit [Finite G] [V.Normal] [Z.Normal] in
theorem intersection_le_lower (hCJ : V ⊓ Z ≤ J.map V.subtype)
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) :
    V ⊓ Z ≤ Lₐ := by
  rw [Subgroup.map_inf _ _ _ Subtype.val_injective]
  exact le_inf hCJ (NormalBaseConjugation.intersection_le_ambientLower V Z P e c hc hZ)

include e hc in
omit [Finite G] in
theorem lower_normal (hCJ : V ⊓ Z ≤ J.map V.subtype)
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) : Lᴰ.Normal :=
  NormalBaseIntermediate.upper_normal V Z Lₐ (image_le V (J ⊓ U))
    (intersection_le_lower V Z P e c hc J hCJ hZ)

omit [Finite G] in
theorem conjugation_preserves (hCJ : V ⊓ Z ≤ J.map V.subtype) (z : Z) (v : V) :
    normalConjugation V (z : G) v ∈ J ↔ v ∈ J := by
  rw [← mem_image_iff V J, ← mem_image_iff V J]
  exact (Subgroup.mem_normalizer_iff''.mp
    (NormalBase.intermediate_le_normalizer Jₐ V Z (image_le V J) hCJ z.property)
    (v : G)).symm

variable (hCJ : V ⊓ Z ≤ J.map V.subtype)
  (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G))
  (hNJ : N' ≤ J) {κ : Type} [Fintype κ] [DecidableEq κ]
  (B : J ⧸ N'.subgroupOf J → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hirr : MatchedIntermediateCharacters.ParameterIrreducible J B)

def upperProductSystem :
    QuotientTensorSystem closureInclusion (MatchedIntermediateCharacters.factor P e c hc J)
      B hB Jᴬ N' (Fin P.upperDimension) :=
  (MatchedIntermediateCharacters.upperSystem P e c hc J hNJ B hB hirr).pullbackEquiv
    (subgroupInProductEquiv V J Z)

def lowerProductSystem :
    QuotientTensorSystem closureInclusion (MatchedIntermediateCharacters.factor P e c hc J)
      B hB Lᴰ (N' ⊓ U : Subgroup V) (Fin P.lowerDimension) :=
  (MatchedIntermediateCharacters.lowerSystem P e c hc J hNJ B hB hirr).pullbackEquiv
    (subgroupInProductEquiv V (J ⊓ U) Z)

def productDomainReturn (z : Z) :
    PairedDomainReturn (upperProductSystem V Z P e c hc J hNJ B hB hirr)
      (lowerProductSystem V Z P e c hc J hNJ B hB hirr) :=
  (MatchedIntermediateAmbientConjugation.domainReturn P e c hc J
    (normalConjugation V (z : G))
    (MatchedAmbientConjugation.normalConjugation_fixes V N' z (hZ z.property))
    (conjugation_preserves V Z J hCJ z) hNJ B hB hirr).pullbackBoth
      (subgroupInProductEquiv V J Z) (subgroupInProductEquiv V (J ⊓ U) Z)

theorem productDomainReturn_upper (z : Z) :
    (productDomainReturn V Z P e c hc J hCJ hZ hNJ B hB hirr z).upperDomain =
      @normalConjugation Aⱼ _ Jᴬ (upper_normal V Z J hCJ)
        (Subgroup.inclusion (show Z ≤ Aⱼ from le_sup_right) z) := by
  ext x
  change (((subgroupInProductEquiv V J Z).symm
      (MatchedIntermediateAmbientConjugation.restrictAutomorphism J
        (normalConjugation V (z : G)) (conjugation_preserves V Z J hCJ z)
        (subgroupInProductEquiv V J Z x)) : Aⱼ) : G) =
    (z : G)⁻¹ * ((x : Aⱼ) : G) * (z : G)
  rw [subgroupInProductEquiv_symm_coe,
    MatchedIntermediateAmbientConjugation.restrictAutomorphism_coe,
    normalConjugation_coe, subgroupInProductEquiv_coe]

theorem productDomainReturn_lower (z : Z) :
    (productDomainReturn V Z P e c hc J hCJ hZ hNJ B hB hirr z).lowerDomain =
      @normalConjugation Dⱼ _ Lᴰ (lower_normal V Z P e c hc J hCJ hZ)
        (Subgroup.inclusion (show Z ≤ Dⱼ from le_sup_right) z) := by
  ext x
  change (((subgroupInProductEquiv V (J ⊓ U) Z).symm
      (MatchedIntermediateAmbientConjugation.lowerAutomorphism P e c hc J
        (normalConjugation V (z : G))
        (MatchedAmbientConjugation.normalConjugation_fixes V N' z (hZ z.property))
        (conjugation_preserves V Z J hCJ z)
        (subgroupInProductEquiv V (J ⊓ U) Z x)) : Dⱼ) : G) =
    (z : G)⁻¹ * ((x : Dⱼ) : G) * (z : G)
  rw [subgroupInProductEquiv_symm_coe,
    MatchedIntermediateAmbientConjugation.lowerAutomorphism_coe,
    normalConjugation_coe, subgroupInProductEquiv_coe]

/-- The actual common-conjugator family for the fixed character pair at J.
The cover is intrinsic to JZ, so no ambient cover hypothesis is needed. -/
def conjugationFamily :
    letI : Jᴬ.Normal := upper_normal V Z J hCJ
    letI : Lᴰ.Normal := lower_normal V Z P e c hc J hCJ hZ
    NormalBaseCompositum.ConjugationFamily
      (upperProductSystem V Z P e c hc J hNJ B hB hirr)
      (lowerProductSystem V Z P e c hc J hNJ B hB hirr) Z := by
  letI : Jᴬ.Normal := upper_normal V Z J hCJ
  letI : Lᴰ.Normal := lower_normal V Z P e c hc J hCJ hZ
  exact {
    upperMap := Subgroup.inclusion (show Z ≤ Aⱼ from le_sup_right)
    lowerMap := Subgroup.inclusion (show Z ≤ Dⱼ from le_sup_right)
    upper_cover x := by
      obtain ⟨j, hj, z, hz, heq⟩ := Subgroup.mem_sup_of_normal_right.mp x.property
      exact ⟨⟨⟨j, Subgroup.mem_sup_left hj⟩, hj⟩, ⟨z, hz⟩, Subtype.ext heq.symm⟩
    lower_cover x := by
      obtain ⟨j, hj, z, hz, heq⟩ := Subgroup.mem_sup_of_normal_right.mp x.property
      exact ⟨⟨⟨j, Subgroup.mem_sup_left hj⟩, hj⟩, ⟨z, hz⟩, Subtype.ext heq.symm⟩
    returns := productDomainReturn V Z P e c hc J hCJ hZ hNJ B hB hirr
    upper_conjugation := productDomainReturn_upper V Z P e c hc J hCJ hZ hNJ B hB hirr
    lower_conjugation := productDomainReturn_lower V Z P e c hc J hCJ hZ hNJ B hB hirr }

end Feit.MatchedIntermediateConjugationFamily
