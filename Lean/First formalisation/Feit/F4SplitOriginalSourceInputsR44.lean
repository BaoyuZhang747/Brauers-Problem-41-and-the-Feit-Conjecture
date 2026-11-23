import Feit.F4SplitOriginalSourceBindingR44

/-! The two original split F4 source telescopes, indexed by the original
parameter and character for the final isolated-class exhaustion. These
records contain precisely the retained fixed/opposite source inputs with
original occurrences already removed. They contain no desired extension
or matched relation, and keep one literal field action and rational series.
This source packaging receives no independent mathematical branch credit. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4SplitOriginalSourceInputsR44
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

open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open F4NonsplitOriginalSourceBindingR44

open F4SplitOriginalSourceBindingR44

structure FixedAt {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (c : Kind) (Fdual : MulAut Ddual)
    (t : fixedSubgroup Fdual) (series : fixedSubgroup Fdual → Set (Irr G))
    (chi : Irr G) where
  I : Type
  V : Type
  W : Type
  [sourceInstance1 : Fintype I]
  [sourceInstance2 : AddCommGroup V]
  [sourceInstance3 : Module ℚ V]
  [sourceInstance4 : AddCommGroup W]
  [sourceInstance5 : Module ℚ W]
  P : RootPairing I ℚ V W
  [sourceInstance6 : P.IsCrystallographic]
  [sourceInstance7 : P.IsReduced]
  base : P.Base
  D : BNSubgroups G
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
  hF : F.phi = phi
  lam : C.levi ∅ →* ℂˣ
  hlam : orderOf lam = parameterOrder c
  T : Finset (V ⧸ C.rootSpan ∅)
  hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam)
  hlin : LinearIndependent ℚ (fun q : T => (q : V ⧸ C.rootSpan ∅))
  hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) =
        lam l ^ p
  hcard : Fintype.card T = 4
  hno6 : ∀ i j : T, (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin) i j ≠ 6
  A : T → IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam))
  param : T → ℚ
  hfamily : NormalizedSupportedFamily C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C))
      ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin A param
  W0 : Type
  [sourceInstance10 : Group W0]
  cs : CoxeterSystem (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin) W0
  a : T → ℕ
  hscope : WeylParameterScope cs (Fintype.card k) a param
  hsplit : PrescribedSplittingInput cs (Fintype.card k) a param
  fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
  Phi : CoxeterHeckePresentationR2.Algebra ℂ (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin)
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam))
  hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT hlin)
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i
  Uchar : Type
  [sourceInstance11 : Group Uchar]
  [sourceInstance12 : Fintype Uchar]
  s : fixedSubgroup Fdual
  geometric : Ddual
  hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual)
  hLang : Function.Surjective (lang (centralizerFrobenius Fdual s))
  jordan : Labels c ≃ series s
  unipotent : Labels c → Irr Uchar
  centralInduction : Uchar → ℂ
  hscalar : ∀ j, characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) ((standardInflated C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)))).character
        ((jordan j).val : (G) → ℂ) =
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ)
  hcentral : ∀ j, characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
      (principalMultiplicity c j : ℂ)

attribute [instance] FixedAt.sourceInstance1 FixedAt.sourceInstance2 FixedAt.sourceInstance3 FixedAt.sourceInstance4 FixedAt.sourceInstance5 FixedAt.sourceInstance6 FixedAt.sourceInstance7 FixedAt.sourceInstance8 FixedAt.sourceInstance9 FixedAt.sourceInstance10 FixedAt.sourceInstance11 FixedAt.sourceInstance12

theorem fixed_relation {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (c : Kind) (Fdual : MulAut Ddual)
    (t : fixedSubgroup Fdual) (series : fixedSubgroup Fdual → Set (Irr G))
    (chi : Irr G)
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (horder : orderOf phi = f)
    (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (hchi : chi ∈ series t) (d : FixedAt phi p f c Fdual t series chi)
    (hp : p % parameterOrder c = 1)
    : ∃ Q : CyclotomicMatchedPairRealization G chi.realization
        (CyclicLiftSourceTransportR14.action phi).range,
      Q.pair.alpha.field = cyclotomicField (parameterOrder c) := by
  classical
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
  have h := F4SplitOriginalSourceBindingR44.exists_original_fixed_pair_from_series
    (f := f)
    (C := d.C)
    (p := p)
    (hstruct := d.hstruct)
    (hroot := d.hroot)
    (hlevi := d.hlevi)
    (hconnected := d.hconnected)
    (hproduct := d.hproduct)
    (htwo := d.htwo)
    (hunramified := d.hunramified)
    (hequal := d.hequal)
    (hG1 := d.hG1)
    (hG2 := d.hG2)
    (F := d.F)
    (hOrder := by rw [d.hF]; exact horder)
    (hfaith := by rw [d.hF]; exact hfaith)
    (lam := d.lam)
    (c := c)
    (hlam := d.hlam)
    (T := d.T)
    (hT := d.hT)
    (hlin := d.hlin)
    (hAmbient := hBrauer _)
    (hHP := hBrauer _)
    (hp := hp)
    (hFp := d.hFp)
    (hcard := d.hcard)
    (hno6 := d.hno6)
    (A := d.A)
    (param := d.param)
    (hfamily := d.hfamily)
    (cs := d.cs)
    (a := d.a)
    (hscope := d.hscope)
    (hsplit := d.hsplit)
    (fieldInput := d.fieldInput)
    (Phi := d.Phi)
    (hgenerator := d.hgenerator)
    (chi := chi)
    (Fdual := Fdual)
    (s := d.s)
    (t := t)
    (geometric := d.geometric)
    (hgeometric := d.hgeometric)
    (hLang := d.hLang)
    (series := series)
    (hseries := hseries)
    (jordan := d.jordan)
    (unipotent := d.unipotent)
    (centralInduction := d.centralInduction)
    (hscalar := d.hscalar)
    (hcentral := d.hcentral)
    (hchi := hchi)
  rw [d.hF] at h
  exact h

structure OppositeAt {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (c : Kind) (Fdual : MulAut Ddual)
    (t : fixedSubgroup Fdual) (series : fixedSubgroup Fdual → Set (Irr G))
    (chi : Irr G) where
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
  D : BNSubgroups G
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
  hF : F.phi = phi
  lam : C.levi ∅ →* ℂˣ
  hlam : orderOf lam = parameterOrder c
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
  hq : Fintype.card k = p ^ f
  hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) = lam l ^ p
  hN : ∀ l : C.levi ∅, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G))) (C.levi ∅) (C.levi ∅)
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp ((lift_normalizes_levi C ((standardLongest C ((allBaseChoices C)))) ∅ ((Finset.empty_subset base.support)) hminus ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) (C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) (C.lift_quotient (opposition C ((standardLongest C ((allBaseChoices C)))) ∅))))) l) = (lam l)⁻¹
  hcard : Fintype.card T = 4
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
  Uchar : Type
  [sourceInstance16 : Group Uchar]
  [sourceInstance17 : Fintype Uchar]
  s : fixedSubgroup Fdual
  geometric : Ddual
  hgeometric : geometric * (s : Ddual) * geometric⁻¹ = (t : Ddual)
  hLang : Function.Surjective (lang (centralizerFrobenius Fdual s))
  jordan : Labels c ≃ series s
  unipotent : Labels c → Irr Uchar
  centralInduction : Uchar → ℂ
  hscalar : ∀ j, characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) ((standardInflated C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)))).character
        ((jordan j).val : (G) → ℂ) =
      characterInnerProduct centralInduction (unipotent j : Uchar → ℂ)
  hcentral : ∀ j, characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
      (principalMultiplicity c j : ℂ)
  hScope : SourceScope ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)) a (Fintype.card k : ℝ) sqrtq
  hOne : AtOneLabelInput a Phi ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)) v
  hPositive : AtPositiveLabelInput (E := IntertwiningMap chi.realization.representation (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)))
      a Phi (Fintype.card k : ℝ) sqrtq
      ((CarterGammaWholeIsotypicScalarR28.postcomposition (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)) chi.realization.representation).comp
        Psi.toAlgHom)
  hWall : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G))) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G)) l) = (linearCharacterRepresentation lam) l) →
      ∃ (S0 : T → (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (alpha : T → ℝ),
        CanonicalWallNormalization C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)
          F.phi ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G)) Xi T hT A param S0 alpha
  hLongest : ∀ (Xi : Representation ℂ (carrier F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G))) (Fin 1 → ℂ)),
      (∀ l : C.levi ∅, Xi (lowerHom F.phi (C.levi ∅) ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G)) l) = (linearCharacterRepresentation lam) l) →
      ∀ l : List T, ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).IsReduced l →
      (∀ w : (generated (simple C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ (linearCharacterRepresentation lam) T hT)), ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).length w ≤ ((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).length (((system C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam) T hT hlin hextreme hgen)).wordProd l)) →
      ∃ (Slong : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ)) (along : ℂ),
        CanonicalLongestNormalization C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)
          F.phi ((C.lift (opposition C ((standardLongest C ((allBaseChoices C)))) ∅)) : (G)) Xi T hT A param l Slong along

attribute [instance] OppositeAt.sourceInstance1 OppositeAt.sourceInstance2 OppositeAt.sourceInstance3 OppositeAt.sourceInstance4 OppositeAt.sourceInstance5 OppositeAt.sourceInstance6 OppositeAt.sourceInstance7 OppositeAt.sourceInstance8 OppositeAt.sourceInstance9 OppositeAt.sourceInstance10 OppositeAt.sourceInstance11 OppositeAt.sourceInstance12 OppositeAt.sourceInstance13 OppositeAt.sourceInstance14 OppositeAt.sourceInstance15 OppositeAt.sourceInstance16 OppositeAt.sourceInstance17

theorem opposite_relation {G Ddual : Type} [Group G] [Fintype G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (c : Kind) (Fdual : MulAut Ddual)
    (t : fixedSubgroup Fdual) (series : fixedSubgroup Fdual → Set (Irr G))
    (chi : Irr G)
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (horder : orderOf phi = f)
    (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (hchi : chi ∈ series t) (d : OppositeAt phi p f c Fdual t series chi)
    (hp : p % parameterOrder c = parameterOrder c - 1)
    (hqmod : p ^ f % parameterOrder c = 1)
    : ∃ Q : CyclotomicMatchedPairRealization G chi.realization
        (CyclicLiftSourceTransportR14.action phi).range,
      Q.pair.alpha.field = cyclotomicField (parameterOrder c) := by
  classical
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
  letI := d.sourceInstance16
  letI := d.sourceInstance17
  have h := F4SplitOriginalSourceBindingR44.exists_original_opposite_pair_from_series
    (f := f)
    (C := d.C)
    (p := p)
    (hstruct := d.hstruct)
    (hroot := d.hroot)
    (hlevi := d.hlevi)
    (hconnected := d.hconnected)
    (hproduct := d.hproduct)
    (htwo := d.htwo)
    (hunramified := d.hunramified)
    (hequal := d.hequal)
    (hG1 := d.hG1)
    (hG2 := d.hG2)
    (F := d.F)
    (hOrder := by rw [d.hF]; exact horder)
    (hfaith := by rw [d.hF]; exact hfaith)
    (lam := d.lam)
    (c := c)
    (hlam := d.hlam)
    (hminus := d.hminus)
    (T := d.T)
    (hT := d.hT)
    (hlin := d.hlin)
    (hextreme := d.hextreme)
    (hgen := d.hgen)
    (hBA := hBrauer _)
    (hp := hp)
    (hq := d.hq)
    (hqmod := hqmod)
    (hFp := d.hFp)
    (hN := d.hN)
    (hcard := d.hcard)
    (hinput := d.hinput)
    (hBH := hBrauer _)
    (A := d.A)
    (param := d.param)
    (hfamily := d.hfamily)
    (a := d.a)
    (ha := d.ha)
    (hparam := d.hparam)
    (hscope := d.hscope)
    (hsplit := d.hsplit)
    (fieldInput := d.fieldInput)
    (sqrtq := d.sqrtq)
    (Phi := d.Phi)
    (Psi := d.Psi)
    (hPsi := d.hPsi)
    (chi := chi)
    (v := d.v)
    (Fdual := Fdual)
    (s := d.s)
    (t := t)
    (geometric := d.geometric)
    (hgeometric := d.hgeometric)
    (hLang := d.hLang)
    (series := series)
    (hseries := hseries)
    (jordan := d.jordan)
    (unipotent := d.unipotent)
    (centralInduction := d.centralInduction)
    (hscalar := d.hscalar)
    (hcentral := d.hcentral)
    (hchi := hchi)
    (hScope := d.hScope)
    (hOne := d.hOne)
    (hPositive := d.hPositive)
    (hWall := d.hWall)
    (hLongest := d.hLongest)
  rw [d.hF] at h
  exact h

end Feit.F4SplitOriginalSourceInputsR44
