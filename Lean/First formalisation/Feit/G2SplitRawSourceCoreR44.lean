import Feit.G2IsolatedOriginalCasesR43

/-! Mechanical separation of the retained original split G2 source fields
from the original-character occurrence. RawInputs is exactly the R43 input
telescope with hocc removed; it contains no desired relation. The following
adapter inserts a separately derived occurrence without changing any root,
torus, full Hecke, positive specialization or normalization object.
This module is source plumbing and receives no independent branch credit. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2SplitRawSourceCoreR44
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

structure RawInputs {X0 : Type} [Group X0] (sigma : X0 →* X0)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma f)] (p q : ℕ)
    (chi : Irr (fixed sigma f)) where
  I : Type
  X : Type
  Y : Type
  [sourceInstance1 : Fintype I]
  [sourceInstance2 : AddCommGroup X]
  [sourceInstance3 : Module ℚ X]
  [sourceInstance4 : AddCommGroup Y]
  [sourceInstance5 : Module ℚ Y]
  P : RootPairing I ℚ X Y
  [sourceInstance6 : P.IsCrystallographic]
  [sourceInstance7 : P.IsReduced]
  base : P.Base
  D : BNSubgroups (fixed sigma f)
  C : RootCoordinates P base D
  hstruct : StructuralDomain C p
  hroot : RootTransporterSignature C p
  hlevi : StandardLeviSignature C p
  hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi
  hproduct : ReducedWordProductSignature C p
  htwo : FixedBaseTwoSignature C p
  hunramified : FixedBaseUnramifiedSignature C p
  hequal : FixedBaseEqualDegreeSignature C p
  hG1 : ReducedGeometrySignature C p
  hG2 : AdditiveGeometrySignature C p
  k : Type
  [sourceInstance8 : Field k]
  [sourceInstance9 : Fintype k]
  pin : SplitFieldPinning C k
  F : FieldAction C pin
  hF : F.phi = automorphism sigma f hf
  lam : C.levi ∅ →* ℂˣ
  hlam : orderOf lam = 3
  hminus : ∀ i : I, P.root (C.act C.longest i) = -P.root i
  T : Finset (X ⧸ C.rootSpan ∅)
  hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam)
  hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅))
  hextreme : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C
    (original_geometry C hstruct hroot hlevi) (allBaseChoices C) ∅
      (linearCharacterRepresentation lam)) q
  hgen : ∀ q ∈ positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam), NonnegativeCombination T q
  V0 : Type
  [sourceInstance10 : AddCommGroup V0]
  [sourceInstance11 : Module (RatFunc ℂ) V0]
  [sourceInstance12 : FiniteDimensional (RatFunc ℂ) V0]
  [sourceInstance13 : Nontrivial V0]
  B : Type
  [sourceInstance14 : Ring B]
  [sourceInstance15 : Algebra (RatFunc ℂ) B]
  hq : Fintype.card k = q
  hqmod : q % 3 = 1
  hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) = lam l ^ p
  hN : ∀ l : C.levi ∅, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f))) (C.levi ∅) (C.levi ∅)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp ((lift_normalizes_levi C ((standardLongest C ((allBaseChoices C)))) ∅ ((Finset.empty_subset base.support)) hminus ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) (C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) (C.lift_quotient (opposition C ((standardLongest C ((allBaseChoices C)))) ∅))))) l) = (lam l)⁻¹
  hcard : Fintype.card T = 2
  ha2 : ∀ i j : T, i ≠ j → (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin) i j = 3
  hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
      ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct))
  A : T → IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam))
  param : T → ℚ
  hfamily : NormalizedSupportedFamily C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C))
      ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin A param
  a : T → ℕ
  ha : ∀ i j, ¬Even ((CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin) i j) → a i = a j
  hparam : ∀ i, param i = (Fintype.card k : ℚ) ^ a i
  hscope : WeylParameterScope ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)) (Fintype.card k) a param
  hsplit : PrescribedSplittingInput ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)) (Fintype.card k) a param
  fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
  sqrtq : ℝ
  Phi : CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin)
      (fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((Polynomial.X : Polynomial ℂ) ^ (2 * a i))) ≃ₐ[RatFunc ℂ]
          (Module.End (RatFunc ℂ) V0 × B)
  Psi : CoxeterHeckePresentationR2.Algebra ℂ (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin)
      (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) ≃ₐ[ℂ] IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam))
  hPsi : ∀ i, Psi (CoxeterHeckePresentationR2.generator ℂ (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin)
      (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i
  v : OrdinaryIrreducibleCharacter (generated (simple C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT))
  hScope : SourceScope ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)) a (Fintype.card k : ℝ) sqrtq
  hOne : AtOneLabelInput a Phi ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)) v
  hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)))
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)) chi.realization.representation).comp
        Psi.toAlgHom)
  hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f))) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f)) l) = (linearCharacterRepresentation lam) l) →
      ∃ (S0 : T → (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (alpha : T → ℝ),
        CanonicalWallNormalization C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)
          F.phi ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f)) Xi T hT A param S0 alpha
  hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f))) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f)) l) = (linearCharacterRepresentation lam) l) →
      ∀ l : List T, ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).IsReduced l →
      (∀ w : (generated (simple C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT)), ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).length w ≤ ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).length (((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).wordProd l)) →
      ∃ (Slong : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)
          F.phi ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (fixed sigma f)) Xi T hT A param l Slong along

attribute [instance] RawInputs.sourceInstance1 RawInputs.sourceInstance2 RawInputs.sourceInstance3 RawInputs.sourceInstance4 RawInputs.sourceInstance5 RawInputs.sourceInstance6 RawInputs.sourceInstance7 RawInputs.sourceInstance8 RawInputs.sourceInstance9 RawInputs.sourceInstance10 RawInputs.sourceInstance11 RawInputs.sourceInstance12 RawInputs.sourceInstance13 RawInputs.sourceInstance14 RawInputs.sourceInstance15

/-- Literal original induced trace, before any constituent is selected. -/
def inducedCharacter {X0 : Type} [Group X0] (sigma : X0 →* X0)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma f)] (p q : ℕ)
    (chi : Irr (fixed sigma f)) (d : RawInputs sigma f hf p q chi) : fixed sigma f → ℂ := by
  letI := d.sourceInstance1
  letI := d.sourceInstance2
  letI := d.sourceInstance3
  letI := d.sourceInstance4
  letI := d.sourceInstance5
  letI := d.sourceInstance6
  letI := d.sourceInstance7
  letI := d.sourceInstance8
  letI := d.sourceInstance9
  letI := d.sourceInstance10
  letI := d.sourceInstance11
  letI := d.sourceInstance12
  letI := d.sourceInstance13
  letI := d.sourceInstance14
  letI := d.sourceInstance15
  exact (Representation.ind (Subgroup.subtype (d.C.parabolic d.base ∅)) ((standardInflated d.C ((standardGeometry d.C ((original_geometry d.C d.hstruct d.hroot d.hlevi)))) ∅ ((Finset.empty_subset d.base.support)) (linearCharacterRepresentation d.lam)))).character

/-- Supply only the independently proved occurrence to the retained input
record; every original root, Hecke and normalization object is unchanged. -/
def withOccurrence {X0 : Type} [Group X0] (sigma : X0 →* X0)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma f)] (p q : ℕ)
    (chi : Irr (fixed sigma f)) (d : RawInputs sigma f hf p q chi)
    (hocc : characterInnerProduct (inducedCharacter sigma f hf p q chi d)
      (chi : fixed sigma f → ℂ) ≠ 0) :
    G2SplitRawSourceR43.Inputs sigma f hf p q chi := by
  letI := d.sourceInstance1
  letI := d.sourceInstance2
  letI := d.sourceInstance3
  letI := d.sourceInstance4
  letI := d.sourceInstance5
  letI := d.sourceInstance6
  letI := d.sourceInstance7
  letI := d.sourceInstance8
  letI := d.sourceInstance9
  letI := d.sourceInstance10
  letI := d.sourceInstance11
  letI := d.sourceInstance12
  letI := d.sourceInstance13
  letI := d.sourceInstance14
  letI := d.sourceInstance15
  exact {
    I := d.I
    X := d.X
    Y := d.Y
    sourceInstance1 := d.sourceInstance1
    sourceInstance2 := d.sourceInstance2
    sourceInstance3 := d.sourceInstance3
    sourceInstance4 := d.sourceInstance4
    sourceInstance5 := d.sourceInstance5
    P := d.P
    sourceInstance6 := d.sourceInstance6
    sourceInstance7 := d.sourceInstance7
    base := d.base
    D := d.D
    C := d.C
    hstruct := d.hstruct
    hroot := d.hroot
    hlevi := d.hlevi
    hconnected := d.hconnected
    hproduct := d.hproduct
    htwo := d.htwo
    hunramified := d.hunramified
    hequal := d.hequal
    hG1 := d.hG1
    hG2 := d.hG2
    k := d.k
    sourceInstance8 := d.sourceInstance8
    sourceInstance9 := d.sourceInstance9
    pin := d.pin
    F := d.F
    hF := d.hF
    lam := d.lam
    hlam := d.hlam
    hminus := d.hminus
    T := d.T
    hT := d.hT
    hlin := d.hlin
    hextreme := d.hextreme
    hgen := d.hgen
    V0 := d.V0
    sourceInstance10 := d.sourceInstance10
    sourceInstance11 := d.sourceInstance11
    sourceInstance12 := d.sourceInstance12
    sourceInstance13 := d.sourceInstance13
    B := d.B
    sourceInstance14 := d.sourceInstance14
    sourceInstance15 := d.sourceInstance15
    hq := d.hq
    hqmod := d.hqmod
    hFp := d.hFp
    hN := d.hN
    hcard := d.hcard
    ha2 := d.ha2
    hinput := d.hinput
    A := d.A
    param := d.param
    hfamily := d.hfamily
    a := d.a
    ha := d.ha
    hparam := d.hparam
    hscope := d.hscope
    hsplit := d.hsplit
    fieldInput := d.fieldInput
    sqrtq := d.sqrtq
    Phi := d.Phi
    Psi := d.Psi
    hPsi := d.hPsi
    v := d.v
    hScope := d.hScope
    hOne := d.hOne
    hPositive := d.hPositive
    hWall := d.hWall
    hLongest := d.hLongest
    hocc := hocc }

end Feit.G2SplitRawSourceCoreR44
