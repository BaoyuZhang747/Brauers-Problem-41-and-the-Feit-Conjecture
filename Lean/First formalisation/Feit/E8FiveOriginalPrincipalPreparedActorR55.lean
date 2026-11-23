import Feit.E8FiveOriginalPrincipalActorR55
import Feit.E8FiveOriginalPrincipalParameterR55
import Feit.E8FiveOriginalPrincipalPeriodR55

/-! The actual principal period and same-family parameter comparison feed
the ONE retained actor constructor. Xi is selected once before W/T/Psi;
the output uses that W's own square root and discharges four-divisibility.
No period, square cardinality, parameter anchor, Xi or matched outcome is
a public input. Original faithful action/root/HC/label population and full
family exhaustion remain explicit separate obligations. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveOriginalPrincipalPreparedActorR55

universe uTail vTail

private theorem eliminate_tail_implication
    {A : Sort uTail} {B : A → Sort vTail}
    {P Q S : (a : A) → B a → Prop} {H : Prop}
    (hH : H) (h : ∃ a b, P a b ∧ Q a b ∧ (H → S a b)) :
    ∃ a b, P a b ∧ Q a b ∧ S a b := by
  obtain ⟨a, b, hp, hq, hs⟩ := h
  exact ⟨a, b, hp, hq, hs hH⟩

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
  [hSimple : IsSimpleGroup G]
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

/-- Prepared same-family output, with actual parameter and period obligations discharged. -/
def OriginalPrincipalPreparedActorResult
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
      (∀ i, param i = (Fintype.card k : ℚ)) ∧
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
      let s := W.extension.z
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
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
          (CyclicAutomorphismAmbient.characterStabilizer eta))

include hSimple hproduct htwo hunramified hequal hG1 hG2 in
private theorem prepare_same_family
    (hpfield : orderOf (p : ZMod 5) = 4) (hfour : 4 ∣ orderOf F.phi)
    (hlam : orderOf lam = 5)
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hresult : E8FiveOriginalPrincipalActorR55.OriginalPrincipalEqualActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi) (hext := hext)
      (hB := hB) (characters := characters) r horder hweyl) :
    OriginalPrincipalPreparedActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi) (hext := hext)
      (hB := hB) (characters := characters) r horder hweyl := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi (∅ : Finset I))
    (C.representative u) (F.levi_map ∅) (hn)
  obtain ⟨W, T, hTall, hlin, hrays, param, Psi, hpos, hPsi,
    tau, htau, hM, hparam, htail⟩ := hresult
  refine ⟨W, T, hTall, hlin, hrays, param, Psi, hpos, hPsi, ?_,
    tau, htau, hM, hparam, ?_⟩
  · intro a
    exact (E8FiveOriginalPrincipalParameterR55.same_family_parameters_eq_card
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F hpfield hfour u hu lam hlam Xi hext hB r horder hweyl
      W T hTall hrays _ param Psi hpos hPsi a).2
  · intro E U alphaH line ell hleft hright hcross hswap hturn
    have hanchor := E8FiveOriginalPrincipalParameterR55.same_family_square_anchor
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F hpfield hfour u hu lam hlam Xi hext hB r horder hweyl
      W T hTall hrays _ param Psi hpos hPsi (ell (Sum.inl 0))
    exact eliminate_tail_implication hfour
      (htail ell hleft hright hcross hswap hturn W.extension.z hanchor)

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

include hSimple hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2
  hpositive hwhole hfull hnormal hgenerator hequivariant hpi hline hp hPhi hN in
/-- The original root/Frobenius/torus diagrams select period data and Xi before
the one same-W actor call. Parameter and quarter-period inputs are derived. -/
theorem exists_original_principal_prepared_realization
    (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (hcard : Fintype.card k = p ^ f)
    (weylAction : D.W →* Equiv.Perm TypeA4PairGlueLatticeR20.glued)
    (hfaithful : Function.Injective weylAction)
    (hactual : weylAction u = TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
      E8FiveOriginalTorusLowerR55.positiveExponent p)
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi (∅ : Finset I) < ⊤) :
    ∃ horder : orderOf F.phi = f, ∃ hweyl : u ^ f = 1,
    ∃ Xi' : Representation ℂ
      (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I))
        (C.representative u)) (Fin 1 → ℂ),
    ∃ hext' : ∀ l : C.levi (∅ : Finset I),
      Xi' (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) =
        linearCharacterRepresentation lam l,
    OriginalPrincipalPreparedActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi') (hext := hext')
      (hB := hB) (characters := characters) f horder hweyl := by
  obtain ⟨horder, _, _, hweyl, hsquare, hfour⟩ :=
    E8FiveOriginalPrincipalPeriodR55.original_principal_period_data
      C (hBN) (hroot hstruct) (hproduct hstruct) F aRoot f hFrob hcard
      u hu pi hpi lam hζ hline hp hPhi hN weylAction hfaithful hactual
  have hpfield : orderOf (p : ZMod 5) = 4 := by
    have hcast : (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) :=
      (ZMod.natCast_mod p 5).symm
    rcases hp with hp | hp
    · rw [hcast, hp]
      exact orderOf_eq_prime_pow (x := (2 : ZMod 5)) (p := 2) (n := 1)
        (by decide) (by decide)
    · rw [hcast, hp]
      exact orderOf_eq_prime_pow (x := (3 : ZMod 5)) (p := 2) (n := 1)
        (by decide) (by decide)
  have hlam := (E8FiveOriginalTorusLowerR55.original_torus_actions
    pi hpi lam hζ hline p hp (F.phiLevi ∅)
    (CarterMovingLeviEquivR15.leviEquiv C (hBN) (hroot hstruct) u ∅ ∅ hu)
    hPhi hN).1
  obtain ⟨Xi', hext', hresult⟩ :=
    E8FiveOriginalPrincipalActorR55.exists_original_principal_equal_realization
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F u hu lam hB hpositive hwhole hBasis hAbsolute
      hfull labels hnormal hgenerator characters hequivariant
      pi hpi hζ hline hp hPhi hN f horder hweyl hsquare houter hcenter hproper
  refine ⟨horder, hweyl, Xi', hext', ?_⟩
  exact prepare_same_family C hstruct hroot hlevi hproduct htwo hunramified hequal
    hG1 hG2 F u hu lam Xi' hext' hB characters hpfield hfour hlam
    f horder hweyl hresult

end Feit.E8FiveOriginalPrincipalPreparedActorR55
