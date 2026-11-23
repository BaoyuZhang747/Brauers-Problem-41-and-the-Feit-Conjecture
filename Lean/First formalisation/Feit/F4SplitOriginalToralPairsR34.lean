import Feit.G2SplitOriginalOppositePairR31

/-! Original F4 split isolated order-three/four toral conclusions. Both full
rank-four product relative systems use their actual normalized Hecke data.
The positive field generator, original source and constituent are fixed.
No full-automorphism recognition, desired extension or matched pair is an input. -/
noncomputable section
namespace Feit.F4SplitOriginalToralPairsR34
set_option Elab.async false
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open CarterOppositionQuotientR24 CarterGammaCoxeterSystemR18 CarterGammaWordMinimumR17
open CarterOppositionRadicalExchangeR25
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterCanonicalSourceNormalizationInputR28 HeckeSameLabelSpecializationInputR28
open HeckePrescribedSplittingInputR28 CarterOriginalOppositeMatchedPairR29
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

private theorem small_relative_rational_conditions {T : Type*} [Fintype T]
    (M : CoxeterMatrix T) (hcard : Fintype.card T = 2 ∨ Fintype.card T = 4)
    (hno6 : ∀ i j : T, M i j ≠ 6) (a : T → ℕ) :
    NoExceptionalComponents M ∧ G2ParameterParity M a := by
  have hc : Fintype.card T ≤ 4 := by rcases hcard with h | h <;> omega
  constructor
  · constructor
    · rintro ⟨e, _⟩
      have he := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at he
      omega
    · rintro ⟨e, _⟩
      have he := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at he
      omega
  · intro e he
    have hm := he.1 0 1
    norm_num [CoxeterMatrix.G₂] at hm
    exact (hno6 (e 0) (e 1) hm).elim

/-- Finite center and outer disjointness use the same faithful field action. -/
private theorem faithful_geometry {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi)) :
    Subgroup.center G = ⊥ ∧
      Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ := by
  constructor
  · apply le_antisymm ?_ bot_le
    intro g hg
    apply Subgroup.mem_bot.mpr
    have hc : MulAut.conj g = (1 : MulAut G) := by
      apply MulEquiv.ext
      intro x
      change g * x * g⁻¹ = x
      rw [← Subgroup.mem_center_iff.mp hg x, mul_inv_cancel_right]
    have he : CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inl g) =
        CyclicLiftSourceTransportR14.action phi 1 := by
      rw [CyclicLiftSourceTransportR14.action_inl, hc, map_one]
    exact congrArg (fun z : Ambient phi => z.left) (hfaith he)
  · apply le_antisymm ?_ bot_le
    intro a ha
    apply Subgroup.mem_bot.mpr
    obtain ⟨g, hg⟩ := ha.2
    let t : Subgroup.zpowers phi := ⟨a, ha.1⟩
    have ht : CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inr t) = a := by
      apply MulEquiv.ext
      intro x
      rw [CyclicLiftSourceTransportR14.action_apply]
      change 1 * a x * 1⁻¹ = a x
      simp
    have he : CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inr t) =
        CyclicLiftSourceTransportR14.action phi (SemidirectProduct.inl g) := by
      rw [ht, CyclicLiftSourceTransportR14.action_inl]
      exact hg.symm
    exact congrArg (fun z : Ambient phi => (z.right : MulAut G)) (hfaith he)

private theorem toral_source_fixed {H : Type*} [Group H]
    (lam : H →* ℂˣ) (d : ℕ) (horder : orderOf lam = d) (p : ℕ) (hp : p % d = 1)
    (a : H ≃* H) (ha : ∀ x, lam (a x) = lam x ^ p) :
    ∀ x, (linearCharacterRepresentation lam).character (a x) =
      (linearCharacterRepresentation lam).character x := by
  have hpow : lam ^ p = lam := by
    calc
      lam ^ p = lam ^ (p % orderOf lam) := (pow_mod_orderOf lam p).symm
      _ = lam := by rw [horder, hp]; exact pow_one lam
  intro x
  change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character (a x) =
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character x
  simp only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  rw [ha]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (DFunLike.congr_fun hpow x)

private theorem toral_opposite_source_fixed {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L) (hn : n ∈ Subgroup.normalizer (L : Set G))
    (lam : L →* ℂˣ) (d : ℕ) (hd : 0 < d) (horder : orderOf lam = d)
    (p : ℕ) (hp : p % d = d - 1)
    (hFp : ∀ l : L, lam (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = lam l ^ p)
    (hN : ∀ l : L, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = (lam l)⁻¹) :
    ∀ l, (linearCharacterRepresentation lam).character (lowerAction phi L n hL hn l) =
      (linearCharacterRepresentation lam).character l := by
  have hperiod : lam ^ d = 1 := by simpa only [horder] using pow_orderOf_eq_one lam
  have hpred : lam ^ (d - 1) = lam⁻¹ := by
    exact eq_inv_iff_mul_eq_one.mpr
      ((pow_succ lam (d - 1)).symm.trans (by
        simpa only [Nat.sub_add_cancel hd] using hperiod))
  have hpow : lam ^ p = lam⁻¹ := by
    calc
      lam ^ p = lam ^ (p % orderOf lam) := (pow_mod_orderOf lam p).symm
      _ = lam⁻¹ := by rw [horder, hp, hpred]
  intro l
  have hcomp : lowerAction phi L n hL hn l =
      CoinducedAutomorphismTransportR13.subgroupEquiv (MulAut.conj n) L L
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn)
        (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
    apply Subtype.ext
    change CyclicLiftSourceTransportR14.action phi (CyclicLiftGeometryR14.lift phi n) l =
      MulAut.conj n (CyclicLiftSourceTransportR14.action phi
        (CyclicLiftGeometryR14.lift phi 1) l)
    rw [CyclicLiftSourceTransportR14.action_lift, CyclicLiftSourceTransportR14.action_lift]
    simp only [MulAut.mul_apply, MulAut.conj_apply, one_mul, inv_one, mul_one]
  change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character _ =
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character l
  simp only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  rw [hcomp, hN, hFp]
  have hv : lam l ^ p = (lam l)⁻¹ := DFunLike.congr_fun hpow l
  rw [hv, inv_inv]

private theorem toral_field {G : Type*} [Group G] [Finite G]
    (lam : G →* ℂˣ) (d : ℕ) (horder : orderOf lam = d) :
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).field = cyclotomicField d := by
  change characterField (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character = _
  have hc : (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character =
      fun g => (lam g : ℂ) := by
    funext g
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character lam g
  rw [hc, linearCharacter_field_eq_cyclotomic,
    LinearCharacterFifthFieldR21.image_card_eq_orderOf, horder]

private theorem even_and_square (d p f : ℕ) (hd : d = 3 ∨ d = 4)
    (hp : p % d = d - 1) (hq : p ^ f % d = 1) :
    Even f ∧ IsSquare (p ^ f) := by
  rcases hd with rfl | rfl
  · exact G2SplitCubicConditionsR31.even_and_square_of_split_mod_three p f hp hq
  · have he : Even f := by
      rcases Nat.even_or_odd f with he | ho
      · exact he
      · obtain ⟨k, hk⟩ := ho
        have hk' : f = k + k + 1 := by omega
        have hb : p ^ k % 4 < 4 := Nat.mod_lt _ (by decide)
        have hc : p ^ k % 4 = 0 ∨ p ^ k % 4 = 1 ∨
            p ^ k % 4 = 2 ∨ p ^ k % 4 = 3 := by omega
        rw [hk', pow_add, pow_add, pow_one, Nat.mul_mod (p ^ k * p ^ k) p 4,
          Nat.mul_mod (p ^ k) (p ^ k) 4, hp] at hq
        rcases hc with h | h | h | h <;> rw [h] at hq <;> norm_num at hq
    exact ⟨he, he.isSquare_pow p⟩

private theorem matched_of_extension {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (f : ℕ) (hOrder : orderOf phi = f)
    (L : Subgroup G) (n : G) (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G)) (hfix : phi n = n) (hpow : n ^ f ∈ L)
    (lam : OrdinaryIrreducibleCharacter L)
    (Xi : Representation ℂ (carrier phi L n) (Fin lam.dimension → ℂ))
    (hext : ∀ l : L, Xi (lowerHom phi L n l) = lam.representation l)
    (chi : Irr G) (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (carrier phi L n))
    (hConclusion : ExtensionConclusion phi L n hL hn f hOrder hfix hpow
      lam Xi hext chi.realization hBA hBH)
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤) (hfield : chi.field ≤ lam.field) :
    ∃ Q : CyclotomicMatchedPairRealization G chi.realization (CyclicLiftSourceTransportR14.action phi).range,
      Q.pair.alpha.field = lam.field := by
  classical
  letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
  obtain ⟨_E, _hEi, _hEinl, _hreturn, hmatched⟩ := hConclusion
  obtain ⟨Q0, _hAlpha, hAf, _hupper, _hlower⟩ := hmatched houter hcenter hproper
    (by simpa only [Irr.realization_field] using hfield)
  let Q : CyclotomicMatchedPairRealization G chi.realization (CyclicLiftSourceTransportR14.action phi).range := {
    ambient := Ambient phi
    normal := normal phi
    lower := carrier phi L n
    normalEquiv := (normalEquiv phi).symm
    actionGroup := conjugationImage (normal phi)
    pair := Q0
    action_image := by rw [← MonoidHom.range_comp]; rfl }
  exact ⟨Q, hAf⟩

section Fixed
variable {G : Type*} [Group G] [Fintype G] (f : ℕ)
  {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups G} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hOrder : orderOf F.phi = f)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action F.phi))
  (lam : C.levi ∅ →* ℂˣ) (d : ℕ) (hlam : orderOf lam = d)
  (T : Finset (V ⧸ C.rootSpan ∅))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
  (hlin : LinearIndependent ℚ (fun q : T => (q : V ⧸ C.rootSpan ∅)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base ∅) 1))

local notation "S" => G
local notation "rho" => linearCharacterRepresentation lam
local notation "hirr" => linearCharacterRepresentation_irreducible lam
local notation "hJ" => (Finset.empty_subset base.support)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) ∅ hJ rho
local notation "Z" => standardInflated C (geo) ∅ hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (longest) ∅ rho T hT hlin

include hOrder hfaith hconnected hproduct htwo hunramified hequal hG1 hG2 hlam
  hAmbient hHP in
/-- The original split toral fixed branch, for the ordinary field-action range. -/
theorem exists_original_fixed_pair
    (hp : p % d = 1)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) =
        lam l ^ p)
    (hcard : Fintype.card T = 4) (hno6 : ∀ i j : T, M i j ≠ 6)
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      ∅ hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap R R)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i)
    (chi : Irr S)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
      (chi : S → ℂ) ≠ 0) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (CyclicLiftSourceTransportR14.action F.phi).range,
      Q.pair.alpha.field = cyclotomicField d := by
  classical
  letI : IsIrreducible rho := hirr
  have hsource := toral_source_fixed lam d hlam p hp
    (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _)) hFp
  obtain ⟨Xi, hext⟩ := CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _)
    f hOrder (map_one F.phi) (by simpa only [one_pow] using (C.levi ∅).one_mem)
    rho hirr hsource
  have hcusp : Cuspidal C ∅ rho := by
    intro J hJ0
    exact (Finset.not_ssubset_empty J hJ0).elim
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character =
      (R).character := Representation.char_iso
        (FiniteIndexInductionEquiv.equiv (C.parabolic base ∅) (Z))
  have hoc : characterInnerProduct (chi : S → ℂ) (R).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]
    exact hocc
  have hrational := small_relative_rational_conditions (M) (Or.inr hcard) hno6 a
  have hfield := (CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) ∅ hJ rho T hT hlin
    A param hfamily cs a hscope hsplit fieldInput (Or.inr hrational)
    Phi hgenerator chi hoc).2
  have hsourceField : characterField (rho).character = cyclotomicField d :=
    toral_field lam d hlam
  obtain ⟨Xhat, U, hX, hinv, hU, hmultiple, hreturn, hmatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F ∅ hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  letI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hproper := (G2SplitOriginalGeometryR31.borel_and_torus_proper
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) rho T hT).1
  have hsourceField' : (sourceCharacter C ∅ rho hirr).field = characterField (rho).character :=
    Irr.field_ofOrdinary _
  obtain ⟨hcenter, houter⟩ := faithful_geometry F.phi hfaith
  obtain ⟨Q0, hAlpha, hUpper, hLower⟩ := hmatched houter hcenter hproper
    (by rw [hsourceField']; exact hfield)
  let Q : CyclotomicMatchedPairRealization S chi.realization (CyclicLiftSourceTransportR14.action F.phi).range := {
    ambient := Ambient F.phi
    normal := normal F.phi
    lower := carrier F.phi (C.parabolic base ∅) 1
    normalEquiv := (normalEquiv F.phi).symm
    actionGroup := conjugationImage (normal F.phi)
    pair := Q0
    action_image := by rw [← MonoidHom.range_comp]; rfl }
  refine ⟨Q, ?_⟩
  change Q0.alpha.field = cyclotomicField d
  rw [hAlpha, CarterOriginalNormalSourceCharacterR25.normalCharacter_field]
  exact hsourceField

end Fixed

section Opposite
variable {G : Type*} [Group G] [Fintype G] (f : ℕ)
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups G} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hOrder : orderOf F.phi = f)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action F.phi))
  (lam : C.levi ∅ →* ℂˣ) (d : ℕ) (hlam : orderOf lam = d)
  (hminus : ∀ i : I, P.root (C.act C.longest i) = -P.root i)
  (T : Finset (X ⧸ C.rootSpan ∅))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
  (hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) ∅
      (linearCharacterRepresentation lam)) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam), NonnegativeCombination T q)
  (hBA : BrauerRealisationInput (Ambient F.phi))
  {V0 : Type*} [AddCommGroup V0] [Module (RatFunc ℂ) V0]
  [FiniteDimensional (RatFunc ℂ) V0] [Nontrivial V0]
  {B : Type*} [Ring B] [Algebra (RatFunc ℂ) B]

local notation "S" => G
local notation "rho" => linearCharacterRepresentation lam
local notation "hirr" => linearCharacterRepresentation_irreducible lam
local notation "hJ" => (Finset.empty_subset base.support)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "choices" => allBaseChoices C
local notation "longest" => standardLongest C (choices)
local notation "n" => C.lift (opposition C (longest) ∅)
local notation "hn" => C.lift_quotient (opposition C (longest) ∅)
local notation "hnorm" => lift_normalizes_levi C (longest) ∅ hJ hminus (hBN) (root) n hn
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) ∅ hJ rho
local notation "Z" => standardInflated C (geo) ∅ hJ rho
local notation "W0" => generated (simple C (hBN) (root) (hg) (choices) ∅ rho T hT)
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (choices) ∅ rho T hT hlin
local notation "cs" => system C (hBN) (root) (hg) (choices) ∅ hJ rho T hT hlin hextreme hgen

include hOrder hfaith hconnected hproduct htwo hunramified hequal hG1 hG2 hlam hBA in
/-- The original split toral opposite branch, with the same order-three/four source. -/
theorem exists_original_opposite_pair
    (hd : d = 3 ∨ d = 4) (hp : p % d = d - 1)
    (hq : Fintype.card k = p ^ f) (hqmod : p ^ f % d = 1)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) = lam l ^ p)
    (hN : ∀ l : C.levi ∅, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj (n : S)) (C.levi ∅) (C.levi ∅)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm)) l) = (lam l)⁻¹)
    (hcard : Fintype.card T = 4)
    (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      (geo) (hBN) (root))
    (hBH : BrauerRealisationInput (carrier F.phi (C.levi ∅) (n : S)))
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (choices)
      ∅ hJ rho T hT hlin A param)
    (a : T → ℕ) (ha : ∀ i j, ¬Even (M i j) → a i = a j)
    (hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i)
    (hscope : WeylParameterScope (cs) (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput (cs) (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (sqrtq : ℝ)
    (Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V0 × B))
    (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) ≃ₐ[ℂ] IntertwiningMap R R)
    (hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ M
      (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i)
    (chi : Irr S) (v : OrdinaryIrreducibleCharacter W0)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
        (chi : S → ℂ) ≠ 0)
    (hScope : SourceScope (cs) a (Fintype.card k : ℝ) sqrtq)
    (hOne : AtOneLabelInput a Phi (cs) v)
    (hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation R)
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition R chi.realization.representation).comp
        Psi.toAlgHom))
    (hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) (n : S)) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) (n : S) l) = rho l) →
      ∃ (S0 : T → (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (alpha : T → ℝ),
        CanonicalWallNormalization C (hBN) (root) (hg) (choices) ∅ hJ rho
          F.phi (n : S) Xi T hT A param S0 alpha)
    (hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) (n : S)) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) (n : S) l) = rho l) →
      ∀ l : List T, (cs).IsReduced l →
      (∀ w : W0, (cs).length w ≤ (cs).length ((cs).wordProd l)) →
      ∃ (Slong : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C (hBN) (root) (hg) (choices) ∅ hJ rho
          F.phi (n : S) Xi T hT A param l Slong along) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (CyclicLiftSourceTransportR14.action F.phi).range,
      Q.pair.alpha.field = cyclotomicField d := by
  classical
  letI : IsIrreducible rho := hirr
  obtain ⟨heven, hsquare⟩ := even_and_square d p f hd hp hqmod
  have hsquare' : IsSquare (Fintype.card k) := by rw [hq]; exact hsquare
  obtain ⟨_hnormal, hfix, hpow⟩ := G2SplitOriginalGeometryR31.canonical_lift_conditions
    C F (longest) f heven
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> omega
  have hsource := toral_opposite_source_fixed F.phi (C.levi ∅) (n : S) (F.levi_map ∅)
    (hnorm) lam d hdpos hlam p hp hFp hN
  obtain ⟨Xi, hext⟩ := CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi ∅) (n : S) (F.levi_map ∅) (hnorm)
    f hOrder hfix hpow rho hirr hsource
  have hcusp : Cuspidal C ∅ rho := by intro J hJ0; exact (Finset.not_ssubset_empty J hJ0).elim
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character =
      (R).character := Representation.char_iso (FiniteIndexInductionEquiv.equiv (C.parabolic base ∅) (Z))
  have hoc : characterInnerProduct (chi : S → ℂ) (R).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]; exact hocc
  have hparams : (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
      (param i : (⊥ : IntermediateField ℚ ℂ))) =
      (fun i : T => ((Fintype.card k : ℝ) : ℂ) ^ a i) := by
    funext i
    change (param i : ℂ) = ((Fintype.card k : ℝ) : ℂ) ^ a i
    rw [hparam]
    norm_cast
  have hfld := CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (choices) ∅ hJ rho T hT hlin
    A param hfamily (cs) a hscope hsplit fieldInput (Or.inl hsquare')
  rw [hparams] at hfld
  have hfield := (hfld Psi hPsi chi hoc).2
  have hoc' : characterInnerProduct (R).character chi.realization.representation.character ≠ 0 := by
    change characterInnerProduct (R).character chi.realization.character ≠ 0
    rw [Irr.realization_character, ← hind]; exact hocc
  obtain ⟨S0, alpha, hWallXi⟩ := hWall Xi hext
  obtain ⟨weight, c, _hw, _hconj, _hz, _hc, _hrational, hSquare⟩ :=
    CarterOriginalOppositeMatchedPairR29.exists_opposite_pair (V := V0) (B := B)
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F ∅ hJ rho hirr hcusp hminus n hn Xi hext hinput
      (hconnected.whole ∅ hJ 1 rho hirr hcusp) T hT hlin hextreme hgen hBA hBH
      A param S0 alpha hWallXi a ha hparam sqrtq Phi Psi.toAlgHom hPsi
      chi.realization v hoc' hScope hOne hPositive (hLongest Xi hext)
  letI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hproper := (G2SplitOriginalGeometryR31.borel_and_torus_proper
    C (hBN) (hproduct hstruct) (root) (hg) pin (choices) rho T hT).2
  obtain ⟨hcenter, houter⟩ := faithful_geometry F.phi hfaith
  obtain ⟨Q, hQ⟩ := matched_of_extension F.phi f hOrder (C.levi ∅) (n : S)
    (F.levi_map ∅) (hnorm) hfix hpow (OrdinaryIrreducibleCharacter.ofLinearCharacter lam)
    Xi hext chi hBA hBH (hSquare hsquare' f heven hOrder hfix hpow)
    houter hcenter hproper hfield
  refine ⟨Q, hQ.trans ?_⟩
  exact toral_field lam d hlam

end Opposite

end Feit.F4SplitOriginalToralPairsR34
