import Feit.E8FiveOriginalSquareMatchedR54
import Feit.E8FiveOriginalLabelInertiaR51
import Feit.CyclotomicMatchedPairs
import Feit.CyclicAutomorphismCharacters
import Feit.ComponentSourceCondition

/-! On the SAME original eta, canonical pair equivariance derives the square
inertia. Character-independent full automorphism generation then identifies
the full external stabilizer. The actual matched parent is constructed in
the public caller; no matching or stabilizer equality is a raw premise.
This unequal-label branch does not assert full E8 family population. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveOriginalSquareActorR54
open RepresentationIdempotentCornerR2 RationalHeckeCornerR2

section FullActor
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftSourceTransportR14 (action)
open CyclicSquareAmbientR19 (inclusion squareSubgroup)

private theorem square_action {G : Type*} [Group G] [Fintype G] (phi : MulAut G) :
    action (phi ^ 2) = (action phi).comp (inclusion phi) := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro g
  rw [MonoidHom.comp_apply, CyclicLiftSourceTransportR14.action_apply,
    CyclicLiftSourceTransportR14.action_apply]
  rfl

private theorem square_full_actor
    {G Lbl : Type*} [Group G] [Fintype G] (phi : MulAut G)
    (hfull : Function.Surjective (action phi))
    (labels : Ambient phi →* Equiv.Perm (Lbl × Lbl))
    (hnormal : ∀ g : G, labels (SemidirectProduct.inl g) = 1)
    (hgenerator : labels (generatorElement phi) = Equiv.prodComm Lbl Lbl)
    (characters : (Lbl × Lbl) → G → ℂ)
    (hinjective : Function.Injective characters)
    (hequivariant : ∀ (a : Ambient phi) (pair : Lbl × Lbl) (g : G),
      characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
        characters (labels a pair) g)
    (eta : Irr G) (i j : Lbl) (hne : i ≠ j)
    (hEta : ∀ g, eta g = characters (i,j) g) :
    (conjugationImage (normal (phi ^ 2))).map
      (MulAut.congr (normalEquiv (phi ^ 2)).symm).toMonoidHom =
        characterStabilizer eta := by
  rw [← MonoidHom.range_comp]
  change (action (phi ^ 2)).range = characterStabilizer eta
  rw [square_action phi]
  have hfixed (a : Ambient phi) :
      (∀ g, eta (action phi a g) = eta g) ↔ a ∈ squareSubgroup phi := by
    have h := E8FiveOriginalLabelInertiaR51.unequal_character_fixed_iff_square
      phi labels hnormal hgenerator characters hinjective hequivariant i j hne a
    simpa only [hEta, CyclicLiftSourceTransportR14.action_apply] using h
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact (hfixed (inclusion phi x)).mpr ⟨x, rfl⟩
  · intro ha
    obtain ⟨x, rfl⟩ := hfull a
    have hx := (hfixed x).mp ha
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, congrArg (action phi) hy⟩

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
  (hinjective : Function.Injective characters)
  (hequivariant : ∀ (a : CyclicAutomorphismAmbient.Ambient F.phi)
      (pair : Lbl × Lbl) (g : G),
    characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
      characters (labels a pair) g)

include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole hfull hnormal hgenerator hinjective hequivariant in
set_option maxHeartbeats 800000 in
theorem exists_original_unequal_square_realization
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
          let n := fun i => Fin (d₀ i)
          let pn := fun k : Fin m × Fin m => n k.1 × n k.2
          let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
          let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
          ∃ j0 : ∀ k, pn k,
          ∀ (eta : Irr G)
            (fEta : Representation.IntertwiningMap eta.realization.representation
              (Representation.coind (Subgroup.subtype (C.parabolic b J))
                (MonoidHom.comp rho
                  (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))),
            fEta ≠ 0 →
            ∀ (i j : Lbl), i ≠ j →
            (∀ g, eta g = characters (i,j) g) →
            Nonempty (CyclotomicMatchedPairRealization G eta.realization
              (CyclicAutomorphismAmbient.characterStabilizer eta))) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hactual := E8FiveOriginalSquareMatchedR54.exists_original_square_matched
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole
    hBasis hAbsolute r horder hweyl hsquare houter hcenter hproper
  obtain ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, hTensor⟩ := hactual
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, ?_⟩
  intro E U alphaH line ell hleft hright hcross htau htauLeft s hanchor
  obtain ⟨hs, eH, hconstant, haction, hSquare⟩ :=
    hTensor ell hleft hright hcross htau htauLeft s hanchor
  refine ⟨hs, eH, hconstant, ?_⟩
  intro alphaT
  refine ⟨haction, ?_⟩
  intro hfour
  obtain ⟨m, dims, hdims, eA, j0, hfamily⟩ := hSquare hfour
  refine ⟨m, dims, hdims, eA, ?_⟩
  intro n pn ET Phi
  refine ⟨j0, ?_⟩
  intro eta fEta hfEta i j hne hEta
  obtain ⟨pair, hfield⟩ := hfamily eta fEta hfEta
  exact ⟨{
    ambient := CyclicAutomorphismAmbient.Ambient (F.phi ^ 2)
    normal := CyclicAutomorphismAmbient.normal (F.phi ^ 2)
    lower := (CyclicLiftQuotientR14.carrier F.phi (C.levi J)
      (C.representative u)).comap (CyclicSquareAmbientR19.inclusion F.phi)
    normalEquiv := (CyclicAutomorphismAmbient.normalEquiv (F.phi ^ 2)).symm
    actionGroup := conjugationImage (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
    pair := pair
    action_image := square_full_actor F.phi hfull labels hnormal hgenerator
      characters hinjective hequivariant eta i j hne hEta
  }⟩

end Feit.E8FiveOriginalSquareActorR54
