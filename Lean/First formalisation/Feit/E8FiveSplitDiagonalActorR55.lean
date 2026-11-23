import Feit.E8FiveSplitDiagonalMatchedR55
import Feit.E8FiveOriginalLabelInertiaR51
import Feit.CyclotomicMatchedPairs
import Feit.CyclicAutomorphismCharacters
import Feit.ComponentSourceCondition

/-! Original equal-label continuation on the SAME split-diagonal constituent.
The canonical pair action derives phi invariance; the actual matched factory
then selects the upper/lower models once. Character-independent automorphism
generation identifies the full stabilizer from the same equal-label action.
No fixedness, matched pair or stabilizer equality is a public premise.
Actual root/label/actor applicability and family population remain separate. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveSplitDiagonalActorR55

section FullActor
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftSourceTransportR14 (action)

private theorem equal_phi_fixed
    {G Lbl : Type*} [Group G] (phi : MulAut G)
    (labels : Ambient phi →* Equiv.Perm (Lbl × Lbl))
    (hnormal : ∀ g : G, labels (SemidirectProduct.inl g) = 1)
    (hgenerator : labels (generatorElement phi) = Equiv.prodComm Lbl Lbl)
    (characters : (Lbl × Lbl) → G → ℂ)
    (hequivariant : ∀ (a : Ambient phi) (pair : Lbl × Lbl) (g : G),
      characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
        characters (labels a pair) g)
    (eta : Irr G) (i : Lbl) (hEta : ∀ g, eta g = characters (i,i) g) :
    ∀ g, eta (phi g) = eta g := by
  intro g
  have h := E8FiveOriginalLabelInertiaR51.equal_character_fixed
    phi labels hnormal hgenerator characters hequivariant i (generatorElement phi) g
  change characters (i,i) (1 * phi g * 1⁻¹) = characters (i,i) g at h
  simpa only [hEta, one_mul, inv_one, mul_one] using h

private theorem equal_full_actor
    {G Lbl : Type*} [Group G] [Fintype G] (phi : MulAut G)
    (hfull : Function.Surjective (action phi))
    (labels : Ambient phi →* Equiv.Perm (Lbl × Lbl))
    (hnormal : ∀ g : G, labels (SemidirectProduct.inl g) = 1)
    (hgenerator : labels (generatorElement phi) = Equiv.prodComm Lbl Lbl)
    (characters : (Lbl × Lbl) → G → ℂ)
    (hequivariant : ∀ (a : Ambient phi) (pair : Lbl × Lbl) (g : G),
      characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
        characters (labels a pair) g)
    (eta : Irr G) (i : Lbl) (hEta : ∀ g, eta g = characters (i,i) g) :
    (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom =
        characterStabilizer eta := by
  rw [← MonoidHom.range_comp]
  change (action phi).range = characterStabilizer eta
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    intro g
    have h := E8FiveOriginalLabelInertiaR51.equal_character_fixed
      phi labels hnormal hgenerator characters hequivariant i x g
    simpa only [hEta, CyclicLiftSourceTransportR14.action_apply] using h
  · intro _
    obtain ⟨x, hx⟩ := hfull a
    exact ⟨x, hx⟩

end FullActor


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

variable {Lbl : Type*}
  (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action F.phi))
  (labels : CyclicAutomorphismAmbient.Ambient F.phi →* Equiv.Perm (Lbl × Lbl))
  (hnormal : ∀ g : G, labels (SemidirectProduct.inl g) = 1)
  (hgenerator : labels (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
    Equiv.prodComm Lbl Lbl)
  (characters : (Lbl × Lbl) → G → ℂ)
  (hequivariant : ∀ (a : CyclicAutomorphismAmbient.Ambient F.phi)
      (pair : Lbl × Lbl) (g : G),
    characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
      characters (labels a pair) g)

include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole hfull hnormal hgenerator hequivariant in
set_option maxHeartbeats 800000 in
theorem exists_original_equal_diagonal_realization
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
        fEta ≠ 0 → ∀ i : Lbl,
        (∀ g, eta g = characters (i,i) g) →
        Nonempty (CarterCyclotomicCommonReturnR22.Witness
          C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl W (fun i => Fin (d₀ i)) M param Ψ s eH eA j0 eta) ∧
        Nonempty (CyclotomicMatchedPairRealization G eta.realization
          (CyclicAutomorphismAmbient.characterStabilizer eta))) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hreal := E8FiveSplitDiagonalMatchedR55.exists_original_split_diagonal_matched
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole hBasis hAbsolute
    r horder hweyl hsquare houter hcenter hproper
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
  intro eta fEta hfEta i hEta
  have hfix := equal_phi_fixed F.phi labels hnormal hgenerator
    characters hequivariant eta i hEta
  obtain ⟨hw, pair, hfield⟩ := hfamily eta fEta hfEta hfix
  refine ⟨hw, ⟨?_⟩⟩
  exact {
    ambient := CyclicAutomorphismAmbient.Ambient F.phi
    normal := CyclicAutomorphismAmbient.normal F.phi
    lower := CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)
    normalEquiv := (CyclicAutomorphismAmbient.normalEquiv F.phi).symm
    actionGroup := conjugationImage (CyclicAutomorphismAmbient.normal F.phi)
    pair := pair
    action_image := equal_full_actor F.phi hfull labels hnormal hgenerator
      characters hequivariant eta i hEta
  }

end Feit.E8FiveSplitDiagonalActorR55
