import Feit.G2SplitOriginalAllResiduesR43
import Feit.G2OrderTwoNonsplitOriginalUnionR43

/-!
Raw source data for the original split order-three G2 branch, bundled so
that the isolated-case classifier can select it without requiring it in
the order-two or nonsplit cases. All fields are the precise original
Carter/root, ordinary-series and Hecke/cohomology inputs of the retained
endpoint. No extension, matched-pair or common-return conclusion is a field.

The original group uses the displayed Frobenius period f, while q is the
actual field cardinality. Their equality q=p^f is supplied only after the
original-family period deduction. This is a source adapter, not an
independent proof of the original geometric dictionaries.
-/
noncomputable section
set_option Elab.async false
namespace Feit.G2SplitRawSourceR43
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

structure Inputs {X0 : Type} [Group X0] (sigma : X0 →* X0)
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
  hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) ((standardInflated C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) ∅ ((Finset.empty_subset base.support)) (linearCharacterRepresentation lam)))).character
        (chi : (fixed sigma f) → ℂ) ≠ 0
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

attribute [instance] Inputs.sourceInstance1 Inputs.sourceInstance2 Inputs.sourceInstance3 Inputs.sourceInstance4 Inputs.sourceInstance5 Inputs.sourceInstance6 Inputs.sourceInstance7 Inputs.sourceInstance8 Inputs.sourceInstance9 Inputs.sourceInstance10 Inputs.sourceInstance11 Inputs.sourceInstance12 Inputs.sourceInstance13 Inputs.sourceInstance14 Inputs.sourceInstance15

theorem original_relation {X0 : Type} [Group X0] (sigma : X0 →* X0)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma f)] (p q : ℕ)
    (chi : Irr (fixed sigma f))
    (Aut : G2OriginalIsolatedOddR29.FieldRecognition (automorphism sigma f hf) f)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (d : Inputs sigma f hf p q chi) (hqPower : q = p ^ f) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma f)
      chi.realization (characterStabilizer chi)) := by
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
  obtain ⟨Q, _⟩ := G2SplitOriginalAllResiduesR43.exists_original_split_pair
    (sigma := sigma) (f := f) (hf := hf) (Aut := Aut) (chi := chi)
    (C := d.C)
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
    (hF := d.hF)
    (lam := d.lam)
    (hlam := d.hlam)
    (hminus := d.hminus)
    (T := d.T)
    (hT := d.hT)
    (hlin := d.hlin)
    (hextreme := d.hextreme)
    (hgen := d.hgen)
    (hq := d.hq.trans hqPower)
    (hqmod := by simpa only [hqPower] using d.hqmod)
    (hFp := d.hFp)
    (hN := d.hN)
    (hcard := d.hcard)
    (ha2 := d.ha2)
    (hinput := d.hinput)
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
    (v := d.v)
    (hocc := d.hocc)
    (hScope := d.hScope)
    (hOne := d.hOne)
    (hPositive := d.hPositive)
    (hWall := d.hWall)
    (hLongest := d.hLongest)
    (hBA := hBrauer _) (hHP := hBrauer _) (hBH := hBrauer _)
  exact ⟨Q⟩

end Feit.G2SplitRawSourceR43

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.G2IsolatedOriginalCasesR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2OrderTwoNonsplitOriginalUnionR43

/-- The three original source cases from the nonidentity isolated G2
classification. These are raw source packets for the original character,
not assumptions of the desired relation. Constructing their occurrence
from the literal dual-parameter classification remains an explicit original
source-binding obligation, separate from the native case union below. -/
abbrev SourceCases (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (chi : Irr (fixed (pointEnd L sigma) r)) :=
  (OrderTwoInputs L G sigma f r hr chi ⊕ NonsplitInputs p L G sigma f r hr chi) ⊕
    G2SplitRawSourceR43.Inputs (pointEnd L sigma) r hr p (p ^ f) chi

/-- All three isolated source cases yield the same original character's
relation for its full individual stabilizer. The split case, like the
nonsplit case, derives the ordinary period from its actual residue. -/
theorem original_relation_of_source_cases
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r)
    (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
    [Fintype (fixed (pointEnd L sigma) r)] (hq : 3 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      (automorphism (pointEnd L sigma) r hr) r)
    (hcard : Nat.card (fixed (pointEnd L sigma) r) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (chi : Irr (fixed (pointEnd L sigma) r))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (data : SourceCases p L G sigma f r hr chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  cases data with
  | inl d =>
    exact G2OrderTwoNonsplitOriginalUnionR43.original_relation p L G sigma f r hr
      hperiod hq A hcard chi hBrauer d
  | inr d =>
    have hf : 0 < f := by
      rcases hperiod with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hp : p ≠ 3 := by
      intro hp
      have hmod := d.hqmod
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
      rw [hp, hj, pow_succ, Nat.mul_mod] at hmod
      norm_num at hmod
    have hrf : r = f := (hperiod.resolve_left (fun h => hp h.1)).2
    subst r
    exact G2SplitRawSourceR43.original_relation (pointEnd L sigma) f hr p (p ^ f)
      chi A hBrauer d rfl

end Feit.G2IsolatedOriginalCasesR43
