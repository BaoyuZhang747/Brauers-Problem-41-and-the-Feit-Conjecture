import Feit.NormalBaseArbitraryInducedFieldR33
import Feit.NormalBaseMatchedIntermediateGeometry
import Feit.NormalBaseIntermediateInduction

/-! The source-shaped normal-base conclusion for any chosen compositum map.
Its equivariance premise is compositum(iii) on the full ambient lower group,
expressed with actual conjugation equations. No mixed-fixedness, induced-field
conclusion or equality with a separately chosen canonical bijection is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.NormalBaseChosenCorrespondenceR33
open NormalInductionCriterion NormalBaseIntermediate NormalBaseConjugation
open NormalBaseMatchedIntermediate
open MatchedIntermediateInducingCharacters MatchedIntermediateClifford
open MatchedIntermediateAmbientConjugation

variable {G Ω : Type} [Group G] [Fintype G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V)
  (hNJ : N' ≤ J) (hCJ : V ⊓ Z ≤ J.map V.subtype)
  (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G))

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "L" => (J ⊓ U : Subgroup V)
local notation "Jₐ" => J.map V.subtype
local notation "Lₐ" => Subgroup.map V.subtype L
local notation "Nₐ" => N'.map V.subtype
local notation "AJ" => (Jₐ ⊔ Z : Subgroup G)
local notation "DJ" => (Lₐ ⊔ Z : Subgroup G)
local notation "Jᴬ" => Subgroup.subgroupOf Jₐ AJ
local notation "Lᴰ" => Subgroup.subgroupOf Lₐ DJ
local notation "hD" => centralizer_le_lower_image V P e c hc J

def upperAction (z : Z) : MulAut J :=
  restrictAutomorphism J (normalConjugation V (z : G))
    (MatchedIntermediateConjugationFamily.conjugation_preserves V Z J hCJ z)

def lowerAction (z : Z) : MulAut L :=
  lowerAutomorphism P e c hc J (normalConjugation V (z : G))
    (MatchedAmbientConjugation.normalConjugation_fixes V N' (z : G) (hZ z.property))
    (MatchedIntermediateConjugationFamily.conjugation_preserves V Z J hCJ z)

theorem product_cover (K : Subgroup V) (g : (K.map V.subtype ⊔ Z : Subgroup G)) :
    ∃ h : (K.map V.subtype).subgroupOf (K.map V.subtype ⊔ Z), ∃ z : Z,
      g = (h : (K.map V.subtype ⊔ Z : Subgroup G)) * Subgroup.inclusion le_sup_right z := by
  obtain ⟨k, hk, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp g.property
  exact ⟨⟨⟨k, Subgroup.mem_sup_left hk⟩, hk⟩, ⟨z, hz⟩, Subtype.ext he.symm⟩

theorem upperAction_product (z : Z) (j : Jᴬ) :
    subgroupInProductEquiv V J Z
      (normalConjugation (hH := MatchedIntermediateConjugationFamily.upper_normal V Z J hCJ)
        Jᴬ (Subgroup.inclusion le_sup_right z) j) =
      upperAction V Z J hCJ z (subgroupInProductEquiv V J Z j) := by
  let : (Jᴬ).Normal := MatchedIntermediateConjugationFamily.upper_normal V Z J hCJ
  apply Subtype.ext
  apply Subtype.ext
  simp only [subgroupInProductEquiv_coe, normalConjugation_coe,
    upperAction, restrictAutomorphism_coe]
  rfl

theorem lowerAction_product (z : Z) (l : Lᴰ) :
    subgroupInProductEquiv V L Z
      (normalConjugation (hH := MatchedIntermediateConjugationFamily.lower_normal V Z P e c hc J hCJ hZ)
        Lᴰ (Subgroup.inclusion le_sup_right z) l) =
      lowerAction V Z P e c hc J hCJ hZ z (subgroupInProductEquiv V L Z l) := by
  let : (Lᴰ).Normal := MatchedIntermediateConjugationFamily.lower_normal V Z P e c hc J hCJ hZ
  apply Subtype.ext
  apply Subtype.ext
  simp only [subgroupInProductEquiv_coe, normalConjugation_coe,
    lowerAction, lowerAutomorphism_coe]
  rfl

/-- The full ambient form of compositum(iii), with the manuscript's u*x*u^-1 convention. -/
def AmbientEquivariant
    (E : UpperCharacters (theta := theta) e J hNJ ≃ LowerCharacters P e c hc J hNJ)
    (hJ : BrauerRealisationInput J) (hL : BrauerRealisationInput L) : Prop :=
  ∀ (u : G), u ∈ (U).map V.subtype ⊔ Z →
  ∀ (a : MulAut J) (b : MulAut L),
    (∀ j : J, (((a j : J) : V) : G) = u * ((j : V) : G) * u⁻¹) →
    (∀ l : L, (((b l : L) : V) : G) = u * ((l : V) : G) * u⁻¹) →
  ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    FixesFieldInCyclotomicClosure P.alpha.field sigma →
  ∀ x : UpperCharacters (theta := theta) e J hNJ,
    ∃ y : UpperCharacters (theta := theta) e J hNJ,
      y.val = Irr.galoisConjugate hJ sigma (Irr.domainConjugate a x.val) ∧
      (E y).val = Irr.galoisConjugate hL sigma (Irr.domainConjugate b (E x).val)

/-- Every chosen compositum witness gives the original normal-base conclusion. -/
theorem exists_induced_pair
    (E : UpperCharacters (theta := theta) e J hNJ ≃ LowerCharacters P e c hc J hNJ)
    (hJ : BrauerRealisationInput J) (hL : BrauerRealisationInput L)
    (hii : ∀ x : UpperCharacters (theta := theta) e J hNJ, ∀ u : L,
      (u : V) ∈ Subgroup.centralizer (N' : Set V) →
      x.val ⟨(u : V), u.property.1⟩ / x.val 1 = (E x).val u / (E x).val 1)
    (hiii : AmbientEquivariant V Z P e c hc J hNJ E hJ hL)
    (χ : UpperCharacters (theta := theta) e J hNJ)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      ((ambientCharacter V J χ.val.realization).representation.comp (Subgroup.inclusion hCJ)), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ k : (V ⊓ Z : Subgroup G),
        ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V) :
    DJ ≤ AJ ∧ (DJ).relIndex AJ = (N ⊓ H).relIndex N ∧ 1 < (DJ).relIndex AJ ∧
    commonCentralizer Z Jₐ Nₐ ≤ DJ ∧
    ∃ Ξ : OrdinaryIrreducibleCharacter AJ, ∃ Ψ : OrdinaryIrreducibleCharacter DJ,
      Ξ.character = inducedCharacterFunction Jᴬ (upperProductCharacter V Z J χ.val.realization).character ∧
      Ψ.character = inducedCharacterFunction Lᴰ (lowerProductCharacter V Z P c J (E χ).val.realization).character ∧
      Irr.LiesAbove (supplementEmbedding Z Jₐ)
        (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia)) (Irr.ofOrdinary Ξ) ∧
      Irr.LiesAbove (supplementEmbedding Z Lₐ)
        (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia)) (Irr.ofOrdinary Ψ) ∧
      Ψ.field = P.alpha.field ⊔ Ξ.field ∧
      ∀ t : commonCentralizer Z Jₐ Nₐ,
        Ξ.character (centralizerUpper Z Jₐ Nₐ t) / (Ξ.degree : ℂ) =
          Ψ.character (centralizerLower Z Jₐ Lₐ Nₐ hZ hD t) / (Ψ.degree : ℂ) := by
  let ξ := χ.val.realization
  let β := (E χ).val.realization
  let ξₐ := ambientCharacter V J ξ
  let βₐ := ambientCharacter V L β
  have hJV : Jₐ ≤ V := MatchedIntermediateConjugationFamily.image_le V J
  have hLJ : Lₐ ≤ Jₐ := Subgroup.map_mono inf_le_left
  have hCL : V ⊓ Z ≤ Lₐ := central_le_lower_image V Z P e c hc J hCJ hZ
  have hn : ∀ u : L, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
      ξ.character ⟨(u : V), u.property.1⟩ / ξ.character 1 = β.character u / β.character 1 := by
    simpa only [ξ, β, Irr.realization_character] using hii χ
  have hnA := normalized_ambient V P e c hc J ξ β hn
  have hAboveβ : ∃ f : Representation.IntertwiningMap ν.representation
      (βₐ.representation.comp (Subgroup.inclusion hCL)), f ≠ 0 := by
    apply lower_above V Z Jₐ hJV hCJ Lₐ hCL ξₐ βₐ ν hcentral hAbove
    intro x
    exact hnA ⟨(x : G), hCJ x.property, hZ x.property.2⟩
  let Ξ := inducedFromOriginal V Z Jₐ hJV hCJ ξₐ ν hcentral hAbove hinertia
  let Ψ := inducedFromOriginal V Z Lₐ (hLJ.trans hJV) hCL βₐ ν hcentral hAboveβ hinertia
  have hΞ : Ξ.character = inducedCharacterFunction Jᴬ (upperProductCharacter V Z J ξ).character :=
    inducedFromOriginal_character V Z Jₐ hJV hCJ ξₐ ν hcentral hAbove hinertia
  have hΨ : Ψ.character = inducedCharacterFunction Lᴰ (lowerProductCharacter V Z P c J β).character :=
    inducedFromOriginal_character V Z Lₐ (hLJ.trans hJV) hCL βₐ ν hcentral hAboveβ hinertia
  refine ⟨sup_le_sup_right hLJ Z, product_index V Z P e c hc J hCJ hZ hNJ,
    product_index_gt_one V Z P e c hc J hCJ hZ hNJ,
    commonCentralizer_le_lower Z Jₐ Lₐ Nₐ hZ hD, Ξ, Ψ, hΞ, hΨ, ?_, ?_, ?_, ?_⟩
  · exact inducedFromOriginal_liesAbove V Z Jₐ hJV hCJ ξₐ ν hcentral hAbove hinertia
  · exact inducedFromOriginal_liesAbove V Z Lₐ (hLJ.trans hJV) hCL βₐ ν hcentral hAboveβ hinertia
  · let : (Jᴬ).Normal := MatchedIntermediateConjugationFamily.upper_normal V Z J hCJ
    let : (Lᴰ).Normal := MatchedIntermediateConjugationFamily.lower_normal V Z P e c hc J hCJ hZ
    let a := upperAction V Z J hCJ
    let b := lowerAction V Z P e c hc J hCJ hZ
    have hg (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (hs : FixesFieldInCyclotomicClosure (lowerCharacter P e c hc J hNJ).field sigma)
        (x : UpperCharacters (theta := theta) e J hNJ) :
        ∃ y : UpperCharacters (theta := theta) e J hNJ,
          y.val = Irr.galoisConjugate hJ sigma x.val ∧
          (E y).val = Irr.galoisConjugate hL sigma (E x).val := by
      rw [lowerCharacter_field] at hs
      obtain ⟨y, hy, hey⟩ := hiii 1 (Subgroup.one_mem _) (MulEquiv.refl J) (MulEquiv.refl L)
        (by intro j; simp) (by intro l; simp) sigma hs x
      have hid {K : Type} [Group K] [Finite K] (r : Irr K) :
          Irr.domainConjugate (MulEquiv.refl K) r = r := by
        ext k
        simp only [Irr.domainConjugate_apply, MulEquiv.refl_apply]
      exact ⟨y, by simpa only [hid] using hy, by simpa only [hid] using hey⟩
    have hd (z : Z) (x : UpperCharacters (theta := theta) e J hNJ) :
        ∃ y : UpperCharacters (theta := theta) e J hNJ,
          y.val = Irr.domainConjugate (a z) x.val ∧
          (E y).val = Irr.domainConjugate (b z) (E x).val := by
      have hz : (z : G)⁻¹ ∈ (U).map V.subtype ⊔ Z := Subgroup.mem_sup_right (Z.inv_mem z.property)
      obtain ⟨y, hy, hey⟩ := hiii (z : G)⁻¹ hz (a z) (b z)
        (by intro j; simp only [a, upperAction, restrictAutomorphism_coe, normalConjugation_coe, inv_inv])
        (by intro l; simp only [b, lowerAction, lowerAutomorphism_coe, normalConjugation_coe, inv_inv])
        1 (by intro t ht; rfl) x
      exact ⟨y, by simpa only [Irr.galoisConjugate_one] using hy,
        by simpa only [Irr.galoisConjugate_one] using hey⟩
    have hm (z : Z) (n : N'.subgroupOf L) : b z (n : L) = (n : L) := by
      apply Subtype.ext
      exact MatchedAmbientConjugation.normalConjugation_fixes V N' (z : G) (hZ z.property)
        ⟨((n : L) : V), n.property⟩
    have hinv := NormalBaseCorrespondenceFixednessR33.normal_character_invariant
      (N'.subgroupOf L) (lowerNormal P e c hc J hNJ) (lowerExtension P e c hc J hNJ)
      (lowerCharacter P e c hc J hNJ) (lowerNormal_character P e c hc J hNJ)
    have hf := NormalBaseArbitraryInducedFieldR33.field_compositum
      Jᴬ Lᴰ (subgroupInProductEquiv V J Z) (subgroupInProductEquiv V L Z)
      (Subgroup.inclusion le_sup_right) (Subgroup.inclusion le_sup_right)
      (product_cover V Z J) (product_cover V Z L) a b
      (upperAction_product V Z J hCJ) (lowerAction_product V Z P e c hc J hCJ hZ)
      (N'.subgroupOf J).subtype (Irr.ofOrdinary (upperCharacter (theta := theta) e J hNJ))
      (N'.subgroupOf L) (lowerCharacter P e c hc J hNJ) E hJ hL hinv hm hg hd χ Ξ Ψ hΞ hΨ
    rwa [lowerCharacter_field] at hf
  · exact normalized_induced V Z Jₐ Lₐ Nₐ hJV hCJ hLJ hCL hZ hD ξₐ βₐ hnA Ξ Ψ hΞ hΨ

end Feit.NormalBaseChosenCorrespondenceR33
