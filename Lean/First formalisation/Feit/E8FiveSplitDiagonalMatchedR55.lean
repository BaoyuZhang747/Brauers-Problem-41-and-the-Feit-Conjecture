import Feit.E8FiveSplitDiagonalCommonR55
import Feit.CyclicOuterFaithfulGeometryR24
import Feit.CyclicLiftOppositeMatchedPairR28
import Feit.CyclotomicMatchedConstructor

/-! Static original split/diagonal matching continuation. The one actual
Common factory determines the same W, index, eta extension and lower model.
Its literal character identities supply the two restrictions. Outer
faithfulness, centerlessness and the proper original Levi supply geometry;
the centralizer is trivial, so both scalar actions are one. Full external
actor identification and family population remain separate. No closure
model, common-return or matched-pair outcome is a public source premise. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveSplitDiagonalMatchedR55
open CyclicAutomorphismAmbient
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

private theorem split_pair_from_actual_models
    {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤)
    (eta : Irr G) (lam : OrdinaryIrreducibleCharacter L)
    {du dl : ℕ}
    (upper : Representation cyclotomicClosure (Ambient phi) (Fin du → cyclotomicClosure))
    (lower : Representation cyclotomicClosure (carrier phi L n) (Fin dl → cyclotomicClosure))
    (hupper : ∀ g, (upper.character (SemidirectProduct.inl g) : ℂ) =
      eta.realization.character g)
    (hlower : ∀ l : L, (lower.character (lowerHom phi L n l) : ℂ) = lam.character l)
    (hcommon : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure lam.field sigma →
      Nonempty (CyclotomicCommonReturn (normal phi) (carrier phi L n) upper lower sigma)) :
    ∃ P : CyclotomicMatchedPairData (normal phi) (carrier phi L n)
      (eta.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi)), P.alpha.field = lam.field := by
  let eL := CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
    phi L n hL hn r horder hfix hpow
  let alpha := lam.pullbackOfEquiv eL
  have halpha : alpha.field = lam.field :=
    OrdinaryIrreducibleCharacter.pullback_field lam eL.toMonoidHom eL.surjective
  let geo := CyclicOuterFaithfulGeometryR24.geometry phi houter hcenter
    L n hL hn r horder hfix hpow hproper
  have hu (x : normal phi) : (upper.character x.val : ℂ) =
      (eta.realization.pullbackOfEquiv (normalEquiv phi).symm).character x := by
    have hx : (SemidirectProduct.inl ((normalEquiv phi).symm x) : Ambient phi) = x.val :=
      congrArg Subtype.val ((normalEquiv phi).apply_symm_apply x)
    change (upper.character x.val : ℂ) = eta.realization.character ((normalEquiv phi).symm x)
    rw [← hx]
    exact hupper _
  have hl (x : (normal phi ⊓ carrier phi L n : Subgroup (Ambient phi))) :
      (lower.character ⟨x.val, x.property.2⟩ : ℂ) = alpha.character x := by
    have hx : lowerHom phi L n (eL x) = ⟨x.val, x.property.2⟩ :=
      Subtype.ext (CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
        phi L n hL hn r horder hfix hpow x)
    change (lower.character ⟨x.val, x.property.2⟩ : ℂ) = lam.character (eL x)
    rw [← hx]
    exact hlower _
  have hcentral (x : Subgroup.centralizer (normal phi : Set (Ambient phi))) : x.val = 1 :=
    CyclicOuterFaithfulGeometryR24.centralizer_eq_one phi houter hcenter x.val x.property
  let P := cyclotomicMatchedPairOfRepresentations (normal phi) (carrier phi L n)
    (eta.realization.pullbackOfEquiv (normalEquiv phi).symm) alpha geo upper lower hu hl
    (1 : Subgroup.centralizer (normal phi : Set (Ambient phi)) →* cyclotomicClosureˣ)
    (by
      intro x v
      change upper x.val v = (1 : cyclotomicClosure) • v
      rw [hcentral x, map_one]
      simp only [Module.End.one_apply, one_smul])
    (by
      intro x v
      have hx : (⟨x.val, geo.centralizer_le x.property⟩ : carrier phi L n) = 1 :=
        Subtype.ext (hcentral x)
      change lower ⟨x.val, geo.centralizer_le x.property⟩ v = (1 : cyclotomicClosure) • v
      rw [hx, map_one]
      simp only [Module.End.one_apply, one_smul])
    (by
      intro sigma hAlpha
      apply hcommon sigma
      rwa [← halpha])
  exact ⟨P, halpha⟩

private theorem return_tail_nonempty
    {A : Sort*} {B : A → Sort*} {T : Sort*}
    {P Q R : ∀ a, B a → Prop} {S : ∀ a, B a → T → Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ ∃ t : T, S a b t) :
    Nonempty T := by
  obtain ⟨a, b, hP, hQ, hR, t, hS⟩ := h
  exact ⟨t⟩

section FixedModel
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17


open RationalHeckeCornerR2 RepresentationIdempotentCornerR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  {L : Type*} (m : ℕ) (d₀ : Fin m → ℕ)
  (mat : CoxeterMatrix L) (param : L → ℚ)
  (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat
    (fun i => (param i : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
    Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (s : ℚ)
  (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
    (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
      CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
  (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
    StandardMatrixProductCornerR2.MatrixProduct («K» := ℚ) (fun i => Fin (d₀ i)))
  (j0 : ∀ i : (Fin m) × (Fin m), (fun i => Fin (d₀ i)) i.1 × (fun i => Fin (d₀ i)) i.2) (η : Irr G)



private theorem matched_from_same_common_witness
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤)
    (hw : Nonempty (CarterCyclotomicCommonReturnR22.Witness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 η)) :
    ∃ pair : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (η.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pair.alpha.field = characterField rho.character := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : Algebra K cyclotomicClosure :=
    (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
  obtain ⟨w⟩ := hw
  let i := w.index
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let pn := fun i : Fin m × Fin m => Fin (d₀ i.1) × Fin (d₀ i.2)
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ
    (fun i => Fin (d₀ i)) (fun i => Fin (d₀ i)) eA eA
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  let taui := rangeRepresentation (RK) ei
  letI : FiniteDimensional K (Range (RK) ei) :=
    FiniteDimensional.of_injective (rangeEmbedding (RK) ei)
      (rangeEmbedding_injective (RK) ei)
  have hi := w.property
  obtain ⟨hdiag, eEta, t, B, b0, hB0, hBfour, R, hR, hrest, hgen,
    hchi, hfield, hReta, hresteta, hgeneta, htmul, hupper, hlower, hreturns⟩ := hi
  let Reta := CyclicComplexConstituentExtensionR20.extension
    F.phi R taui η.realization.representation eEta
  let chicl := CyclotomicExtensionCharacterR22.closureCharacter
    (FM).field (FiniteCyclotomicRealisation.field_le_closure (FM)) R
  let upper := RepresentationHomBaseChangeR2.coordinates
    (IntegralReduction.baseChange (k := cyclotomicClosure) R)
  let lower := RepresentationHomBaseChangeR2.coordinates
    (IntegralReduction.baseChange (k := cyclotomicClosure) (FM).representation)
  let lam : OrdinaryIrreducibleCharacter (C.levi J) :=
    { dimension := d, representation := rho, irreducible := hirr }
  refine split_pair_from_actual_models F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn) r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
    houter hcenter hproper η lam upper lower ?_ ?_ ?_
  · intro g
    change (upper.character (SemidirectProduct.inl g) : ℂ) = η.realization.character g
    rw [hupper, hchi]
    change LinearMap.trace ℂ _ (Reta (SemidirectProduct.inl g)) = _
    rw [hresteta]
    rfl
  · intro l
    change (lower.character (lowerHom F.phi (C.levi J) (C.representative u) l) : ℂ) =
      rho.character l
    rw [hlower]
    change LinearMap.trace ℂ _ (Xi (lowerHom F.phi (C.levi J) (C.representative u) l)) = _
    rw [hext]
    rfl
  · intro sigma hfix
    exact return_tail_nonempty (hreturns sigma hfix)

end FixedModel


open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})

include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
set_option maxHeartbeats 800000 in
theorem exists_original_split_diagonal_matched
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k))
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl,
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q,
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
    ∃ param : T → ℚ,
    ∃ Ψ : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
        Representation.IntertwiningMap (RK) (RK),
      (∀ i : T, 1 < param i) ∧
      (∀ i : T, (Ψ (CoxeterHeckePresentationR2.generator K M
        (fun j => (param j : K)) i)).toLinearMap =
          (W.normalizations.data (rayIndex i)).2.2.2) ∧
      ∃ tau : Equiv.Perm ↥T,
        (∀ i : T, ∃ c : ℚ, 0 < c ∧
          relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
            c • (tau i : X ⧸ C.rootSpan J)) ∧
        (∀ i j, M (tau i) (tau j) = M i j) ∧
        (∀ i, param (tau i) = param i) ∧
      let E := W.extension.E
      let U := Representation.asGroupHom E
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
        (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
      ∀ (ell : (Fin 4 ⊕ Fin 4) ≃ ↥T),
        (∀ i j : Fin 4,
          M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4,
          M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2) →
        (∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i)) →
        (∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev)) →
      ∀ (s : ℚ), param (ell (Sum.inl 0)) = s ^ 2 →
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
      (4 ∣ orderOf F.phi →
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
      ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
        ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
      ∃ j0 : ∀ i : Fin m × Fin m, Fin (d₀ i.1) × Fin (d₀ i.2),
      ∀ (eta : Irr G)
        (fEta : Representation.IntertwiningMap eta.realization.representation
          (Representation.coind (Subgroup.subtype (C.parabolic b J))
            (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))),
        fEta ≠ 0 → (∀ g, eta (F.phi g) = eta g) →
        Nonempty (CarterCyclotomicCommonReturnR22.Witness
          C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl W (fun i => Fin (d₀ i)) M param Ψ s eH eA j0 eta) ∧
        ∃ pair : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
          (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
          (eta.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
          (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
          pair.alpha.field = characterField rho.character) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hreal := E8FiveSplitDiagonalCommonR55.exists_original_split_diagonal_common
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole hBasis hAbsolute
    r horder hweyl hsquare
  obtain ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, hdiagonal⟩ := hreal
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, ?_⟩
  intro E U alphaH line ell hleft hright hcross htau htauLeft s hanchor
  obtain ⟨hs, eH, hconstant, hact, hsplit⟩ :=
    hdiagonal ell hleft hright hcross htau htauLeft s hanchor
  refine ⟨hs, eH, hconstant, hact, ?_⟩
  intro hfour
  obtain ⟨m, d₀, hd, eA, j0, hfamily⟩ := hsplit hfour
  refine ⟨m, d₀, hd, eA, j0, ?_⟩
  intro eta fEta hfEta hEta
  have hw := hfamily eta fEta hfEta hEta
  refine ⟨hw, ?_⟩
  exact matched_from_same_common_witness C hstruct hroot hlevi F J hJ u hu
    rho hirr Xi hext hB r horder hweyl W m d₀
    (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
    param Ψ s eH eA j0 eta houter hcenter hproper hw

end Feit.E8FiveSplitDiagonalMatchedR55
