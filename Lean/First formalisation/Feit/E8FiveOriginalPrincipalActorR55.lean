import Feit.E8FiveOriginalTorusLowerR55
import Feit.E8FiveSplitDiagonalActorR55

/-! Original principal specialization of the split equal-label actor proof.
The quotient/evaluation/covariance diagrams select Xi ONCE before W. The
principal representation, irreducibility and empty cuspidality are derived.
The result predicate is only an output, verbatim the retained actor result
at that same lambda/Xi. Actual root/HC/labels/full actors and exhaustive
population remain internal; no family or matched outcome is an input. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveOriginalPrincipalActorR55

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
  (F : FieldAction C pin)
  (u : D.W) (hu : C.imageSimple u (∅ : Finset I) = ∅)
  (lam : C.levi (∅ : Finset I) →* ℂˣ)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C (∅ : Finset I) u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)))

  (hwhole : ∀ w : D.W, pairStabilizes C (∅ : Finset I) (linearCharacterRepresentation lam) w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) (∅ : Finset I) u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) (∅ : Finset I) (Finset.empty_subset _) (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I)))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b (∅ : Finset I) (Finset.empty_subset _))))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi (∅ : Finset I) (linearCharacterRepresentation lam)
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

/-- The unchanged actual actor output on the principal line; never an input. -/
def OriginalPrincipalEqualActorResult
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) : Prop :=
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi (∅ : Finset I)) (C.representative u)
      (F.levi_map (∅ : Finset I)) (hn)
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset _) u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl,
    ∃ T : Finset (X ⧸ C.rootSpan (∅ : Finset I)),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam),
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan (∅ : Finset I))),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)) q,
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin
    ∃ param : T → ℚ,
    ∃ Ψ : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
        Representation.IntertwiningMap (RK) (RK),
      (∀ i : T, 1 < param i) ∧
      (∀ i : T, (Ψ (CoxeterHeckePresentationR2.generator K M
        (fun j => (param j : K)) i)).toLinearMap =
          (W.normalizations.data (rayIndex i)).2.2.2) ∧
      ∃ tau : Equiv.Perm ↥T,
        (∀ i : T, ∃ c : ℚ, 0 < c ∧
          relativeEquiv C (∅ : Finset I) u hu (i : X ⧸ C.rootSpan (∅ : Finset I)) =
            c • (tau i : X ⧸ C.rootSpan (∅ : Finset I))) ∧
        (∀ i j, M (tau i) (tau j) = M i j) ∧
        (∀ i, param (tau i) = param i) ∧
      let E := W.extension.E
      let U := Representation.asGroupHom E
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
        (C.levi (∅ : Finset I)) (C.representative u) (F.levi_map (∅ : Finset I)) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C (∅ : Finset I) u r hweyl)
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
          (Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I)))
            (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full (hg) b (∅ : Finset I) (Finset.empty_subset _)))))),
        fEta ≠ 0 → ∀ i : Lbl,
        (∀ g, eta g = characters (i,i) g) →
        Nonempty (CarterCyclotomicCommonReturnR22.Witness
          C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset _) u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB
          r horder hweyl W (fun i => Fin (d₀ i)) M param Ψ s eH eA j0 eta) ∧
        Nonempty (CyclotomicMatchedPairRealization G eta.realization
          (CyclicAutomorphismAmbient.characterStabilizer eta)))

variable
  (pi : Multiplicative TypeA4PairGlueLatticeR20.glued →* C.levi (∅ : Finset I))
  (hpi : Function.Surjective pi)
  {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
  (hline : ∀ x : TypeA4PairGlueLatticeR20.glued,
    lam (pi (Multiplicative.ofAdd x)) = (TypeA4PairOrderFivePointR20.point hζ x).toMul)
  (hp : p % 5 = 2 ∨ p % 5 = 3)
  (hPhi : ∀ x : TypeA4PairGlueLatticeR20.glued,
    F.phiLevi ∅ (pi (Multiplicative.ofAdd x)) = pi (Multiplicative.ofAdd (p • x)))
  (hN : ∀ x : TypeA4PairGlueLatticeR20.glued,
    CarterMovingLeviEquivR15.leviEquiv C
      (And.left (And.right (And.right (And.right (And.right hstruct)))))
      (hroot hstruct) u ∅ ∅ hu (pi (Multiplicative.ofAdd x)) =
    pi (Multiplicative.ofAdd
      ((TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
        E8FiveOriginalTorusLowerR55.positiveExponent p) x)))

include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2
  hpositive hwhole hfull hnormal hgenerator hequivariant hpi hline hp hPhi hN in
/-- Actual lower construction precedes the single same-W constituent factory.
There is no public Xi, extension identity, cuspidality or irreducibility premise. -/
theorem exists_original_principal_equal_realization
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k))
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi (∅ : Finset I) < ⊤) :
    ∃ Xi' : Representation ℂ
      (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I))
        (C.representative u)) (Fin 1 → ℂ),
    ∃ hext' : ∀ l : C.levi (∅ : Finset I),
      Xi' (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) =
        linearCharacterRepresentation lam l,
    OriginalPrincipalEqualActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi') (hext := hext')
      (hB := hB) (characters := characters) r horder hweyl := by
  obtain ⟨hcusp, Xi', hext'⟩ :=
    E8FiveOriginalTorusLowerR55.exists_original_torus_lower_extension
      C (hBN) (hroot hstruct) F u hu pi hpi lam hζ hline hp hPhi hN
      r horder hweyl
  refine ⟨Xi', hext', ?_⟩
  exact E8FiveSplitDiagonalActorR55.exists_original_equal_diagonal_realization
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F ∅ (Finset.empty_subset _) u hu (linearCharacterRepresentation lam)
    (linearCharacterRepresentation_irreducible lam) hcusp Xi' hext' hB
    hpositive hwhole hBasis hAbsolute hfull labels hnormal hgenerator
    characters hequivariant r horder hweyl hsquare houter hcenter hproper

end Feit.E8FiveOriginalPrincipalActorR55
