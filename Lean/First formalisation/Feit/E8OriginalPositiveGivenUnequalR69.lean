import Feit.E8OriginalGivenUnequalMatchedR69
import Feit.E8OriginalPositiveActorR69

/-! SAME prescribed moved E8 character, using the literal positive pinned model
to derive the four actor/properness conditions of the accepted original consumer.
All other original inputs and character data remain explicit.  The algebraic
model, root squares and published natural automorphism equivalence are structural
reference inputs, not constructed by this adapter.  The canonical-family H/e,
dual-torus Kalg/Dstar and positive Hmodel/eModel remain distinct. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalPositiveGivenUnequalR69

private theorem finite_degree_pos (k : Type*) [Field k] [Fintype k]
    (p f : ℕ) (hcard : Fintype.card k = p ^ f) : 0 < f := by
  apply Nat.pos_of_ne_zero
  intro hf
  have hcardOne : Fintype.card k = 1 := by simpa only [hf, pow_zero] using hcard
  have hlt : 1 < 1 := hcardOne ▸ (Fintype.one_lt_card (α := k))
  exact (Nat.lt_irrefl 1) hlt

section Original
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


variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
local notation "rho" => (linearCharacterRepresentation lam)
local notation "J" => (∅ : Finset I)
local notation "hJempty" => (Finset.empty_subset b.support)


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


variable {H SC A : Type} [Group H] [Group SC] [Group A] [Fintype A]
  (E : Set (Irr G)) (UH : Set (Irr H)) (UC : Set (Irr SC)) (UA : Set (Irr A))
  (Jcanon : E ≃ UH) (cover : UH ≃ UC) (product : UC ≃ UA × UA)
  (partitions : UA ≃ PartitionJordanStringsR3.PartitionOf 5)
  (q : SC →* H) (e : SC ≃* A × A)
  (hcover : ∀ (v : UH) (c : SC), (cover v).val c = v.val (q c))
  (hproductTrace : ∀ (v : UC) (c : SC), v.val c =
    (product v).1.val (e c).1 * (product v).2.val (e c).2)
  (beta : MulAut H) (gamma : MulAut SC) (a1 a2 : MulAut A)
  (hstable : ∀ v : E, Irr.automorphism F.phi v.val ∈ E)
  (hJ : ∀ (v : E) (h : H),
    (Jcanon ⟨Irr.automorphism F.phi v.val, hstable v⟩).val (beta h) = (Jcanon v).val h)
  (hq : ∀ c : SC, q (gamma c) = beta (q c))
  (hchart : ∀ c : SC, e (gamma c) = (a1 (e c).2, a2 (e c).1))
  (hfix1 : ∀ (v : UA) (x : A), v.val (a1 x) = v.val x)
  (hfix2 : ∀ (v : UA) (x : A), v.val (a2 x) = v.val x)
  (B : Subgroup A)
  (hprincipal : ∀ v : UA, characterInnerProduct (v.val : A → ℂ)
    (inducedCharacterFunction B (fun _ => (1 : ℂ))) ≠ 0)
  (chi : Irr G)

local notation "familyIrr" => E8OriginalCanonicalPrincipalFamilyR57.characters
  E UH UC UA Jcanon cover product partitions
local notation "familyCharacter" => (fun pair => (familyIrr pair : G → ℂ))

variable
  (hHC : ∀ v : E,
    characterInnerProduct (v.val : G → ℂ)
      (inducedCharacterFunction (C.parabolic b (∅ : Finset I))
        (Representation.character (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset _)))))) =
    characterInnerProduct (fun x : A × A => (cover (Jcanon v)).val (e.symm x))
      (fun x : A × A => inducedCharacterFunction B (fun _ => (1 : ℂ)) x.1 *
        inducedCharacterFunction B (fun _ => (1 : ℂ)) x.2))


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


variable (Kalg : Type) [Field Kalg]
  (Dstar : Grp (Over (Spec (CommRingCat.of Kalg))))
  (L : AddSubgroup TypeA4PairGlueLatticeR20.WeightPair)
  (coordinates : E8A4PairCentralIsogenyStatementR57.TorusCoordinates Kalg L Dstar)
  (sD : AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X))
  (hinput : E8OriginalPrincipalRootDictionaryR57.OriginalPrincipalRootInput
    Kalg Dstar L coordinates C (original_geometry C hstruct hroot hlevi) (allBaseChoices C)
    lam sD rootStar rootCoroot dualAction)
  (hpointOrder : orderOf sD = 5)
  (Qroot : RootPairing
    {a : I // E8OriginalPrincipalRootDictionaryR57.rootValue
      Kalg Dstar L coordinates (rootStar a) sD = 1} ℚ X Y)
  (betaRoot : Qroot.Base)
  (hQroot : ∀ a, Qroot.root a = P.root a.val)
  (hrootPositive : ∀ a, betaRoot.IsPos a ↔ b.IsPos a.val)


variable [hQcrystal : Qroot.IsCrystallographic]
  [hQreduced : Qroot.IsReduced]
  (coordinate : X →ₗ[ℚ] E8A4RestrictedPositiveSupportR58.V)
  (hinj : Function.Injective coordinate)
  (hcoordinatePositive : ∀ a, betaRoot.IsPos a ↔
    E8A4RestrictedPositiveSupportR58.Positive (coordinate (Qroot.root a)))
  (hcoverage : ∀ x, E8A4RestrictedPositiveSupportR58.Positive x →
    ∃ a, coordinate (Qroot.root a) = x)
  (hnatural : ∀ a, coordinate (P.root a) =
    (TypeA4LatticeRationalFormR20.center (rootStar a).val.1,
      TypeA4LatticeRationalFormR20.center (rootStar a).val.2))
  (hpairing : ∀ a a', P.pairing a a' =
    TypeA4PairGlueFormR20.pairForm (rootStar a).val (rootStar a').val)
  (hrootAction : ∀ a, coordinate ((C.rootWeyl u) • P.root a) =
    (TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).1),
      TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).2)))



include partitions hB hSimple hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2
  hpositive hwhole hpi hline hp hPhi hN hcover hproductTrace hJ hq hchart
  hfix1 hfix2 hprincipal hHC hQcrystal hQreduced
  hinput hpointOrder hQroot hrootPositive hinj hcoordinatePositive hcoverage
  hnatural hpairing hrootAction in
/-- SAME given unequal character, with actor and properness derived from the
SAME positive model.  Degree positivity is derived internally from hcard. -/
theorem exists_original_positive_given_unequal_principal_matched
    (hchi : chi ∈ E) (hchiMoved : ¬ ∀ g : G, chi (F.phi g) = chi g)
    (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (hcard : Fintype.card k = p ^ f)
    (weylAction : D.W →* Equiv.Perm TypeA4PairGlueLatticeR20.glued)
    (hfaithful : Function.Injective weylAction)
    (hactual : weylAction u = TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
      E8FiveOriginalTorusLowerR55.positiveExponent p)
    (Kmodel : Type) [Field Kmodel] [IsAlgClosed Kmodel] [CharP Kmodel p]
    (Hmodel : Grp (Over (Spec (CommRingCat.of Kmodel)))) (FpModel : End Hmodel)
    (ikModel : k →+* Kmodel)
    (eModel : G ≃* EndomorphismFixedPeriodR11.fixed
      (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f)
    (xModel : I → Multiplicative Kmodel →*
      (AlgebraicSchemeActionR8.base Kmodel ⟶ Hmodel.X))
    (hpinModel : ∀ (a : I) (t : k),
      (eModel (pin.x a (Multiplicative.ofAdd t))).val =
        xModel a (Multiplicative.ofAdd (ikModel t)))
    (hpositiveModel : ∀ (a : I) (t : Kmodel),
      (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel)
          (xModel a (Multiplicative.ofAdd t)) = xModel a (Multiplicative.ofAdd (t ^ p)))
    (naturalModel : CyclicAutomorphismAmbient.Ambient
        (EndomorphismFixedPeriodR11.automorphism
          (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f
          (finite_degree_pos k p f hcard)) ≃*
      MulAut (EndomorphismFixedPeriodR11.fixed
        (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f))
    (hnormalModel : ∀ s : EndomorphismFixedPeriodR11.fixed
        (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f,
      naturalModel (SemidirectProduct.inl s) = MulAut.conj s)
    (hgeneratorModel : naturalModel
        (CyclicAutomorphismRepresentationR14.generatorElement
          (EndomorphismFixedPeriodR11.automorphism
            (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f
            (finite_degree_pos k p f hcard))) =
      EndomorphismFixedPeriodR11.automorphism
        (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f
        (finite_degree_pos k p f hcard)) :
    Nonempty (CyclotomicMatchedPairRealization G chi.realization
      (CyclicAutomorphismAmbient.characterStabilizer chi)) := by
  have hActor := E8OriginalPositiveActorR69.original_actor_and_properness
    C hBN (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob f
    (finite_degree_pos k p f hcard) hcard Kmodel Hmodel FpModel ikModel eModel
    xModel hpinModel hpositiveModel naturalModel hnormalModel hgeneratorModel
  exact E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched
    (G := G) (I := I) (X := X) (Y := Y)
    (hSimple := hSimple) (P := P) (b := b) (D := D)
    (C := C) (p := p) (hstruct := hstruct) (hroot := hroot)
    (hlevi := hlevi) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (k := k)
    (pin := pin) (F := F) (u := u) (hu := hu)
    (lam := lam) (hB := hB) (hpositive := hpositive) (hwhole := hwhole)
    (hBasis := hBasis) (hAbsolute := hAbsolute) (H := H) (SC := SC)
    (A := A) (E := E) (UH := UH) (UC := UC)
    (UA := UA) (Jcanon := Jcanon) (cover := cover) (product := product)
    (partitions := partitions) (q := q) (e := e) (hcover := hcover)
    (hproductTrace := hproductTrace) (beta := beta) (gamma := gamma) (a1 := a1)
    (a2 := a2) (hstable := hstable) (hJ := hJ) (hq := hq)
    (hchart := hchart) (hfix1 := hfix1) (hfix2 := hfix2) (B := B)
    (hprincipal := hprincipal) (hfull := hActor.2.2.1) (chi := chi) (hHC := hHC)
    (pi := pi) (hpi := hpi) (ζ := ζ) (hζ := hζ)
    (hline := hline) (hp := hp) (hPhi := hPhi) (hN := hN)
    (Kalg := Kalg) (Dstar := Dstar) (L := L) (coordinates := coordinates)
    (sD := sD) (rootStar := rootStar) (rootCoroot := rootCoroot) (dualAction := dualAction)
    (hinput := hinput) (hpointOrder := hpointOrder) (Qroot := Qroot) (betaRoot := betaRoot)
    (hQroot := hQroot) (hrootPositive := hrootPositive) (hQcrystal := hQcrystal) (hQreduced := hQreduced)
    (coordinate := coordinate) (hinj := hinj) (hcoordinatePositive := hcoordinatePositive) (hcoverage := hcoverage)
    (hnatural := hnatural) (hpairing := hpairing) (hrootAction := hrootAction) (hchi := hchi)
    (hchiMoved := hchiMoved) (aRoot := aRoot) (f := f) (hFrob := hFrob)
    (hcard := hcard) (weylAction := weylAction) (hfaithful := hfaithful) (hactual := hactual)
    (houter := hActor.2.2.2.2.1) (hcenter := hActor.2.2.2.1) (hproper := hActor.2.2.2.2.2)

end Original
end Feit.E8OriginalPositiveGivenUnequalR69
