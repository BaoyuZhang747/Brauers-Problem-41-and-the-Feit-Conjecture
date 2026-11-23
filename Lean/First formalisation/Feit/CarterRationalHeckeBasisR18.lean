import Feit.CarterNormalizedHeckeRepresentationR18
import Feit.HeckeScalarExtensionR18
import Mathlib.LinearAlgebra.Basis.Basic

/-! The actual supported normalized operators produce a basis of the literal
rational Hecke quotient. Rational independence is reflected through the
proved complex evaluator, while spanning and reduced-word independence
come from the original relative geometry. No Coxeter-basis input is added. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRationalHeckeBasisR18
open Representation CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open CoinducedSupportBasisR17 CarterCoefficientSupportSpaceR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 ParabolicLeviProjectionR13
open CarterGammaWordMinimumR17 CarterGammaWordActionR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open FinitePositiveConeGeneratorsR17 CarterSupportBasisComparisonR17
open CoxeterHeckePresentationR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_reduced_basis {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
    (hcusp : Cuspidal C J rho) (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) 
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    let s := simple C hBN hroot hgeo longest J rho T hT
    let M := CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
    ∀ A : T → End (C.parabolic b J) Z,
      (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
      (∀ i, A i ≠ 0) → ∀ param : T → ℚ,
      (∀ i, 1 < param i) →
      (∀ i, (A i).toLinearMap * (A i).toLinearMap =
        ((param i : ℂ) - 1) • (A i).toLinearMap + (param i : ℂ) • 1) →
      (∀ i, LinearIndependent ℂ ![(A i).toLinearMap, 1]) →
      ∃ B : Module.Basis (generated s) ℚ
          (CoxeterHeckePresentationR2.Algebra ℚ M param),
        ∀ l : List T, IsReduced s (simple_square C hBN hroot hgeo longest J rho T hT) l →
          B (wordElement s l) = word (generator ℚ M param) l := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s M A hA hnA param hparam hquad hind
  let t := fun i : T => (A i).toLinearMap
  let q := fun i : T => algebraMap ℚ ℂ (param i)
  obtain ⟨f₀, hf₀, _, _⟩ :=
    CarterNormalizedHeckeRepresentationR18.exists_faithful_realization
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
      hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen hlin
      A hA hnA param hparam hquad hind
  have hq : q = (fun i : T => (param i : ℂ)) :=
    funext fun i => eq_ratCast (algebraMap ℚ ℂ) (param i)
  have hf : ∃ f : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ]
      Module.End ℂ (coindV (C.parabolic b J).subtype Z),
      ∀ i, f (generator ℂ M q i) = t i := by
    rw [hq]
    exact ⟨f₀, hf₀⟩
  obtain ⟨f, hfgen⟩ := hf
  have hfword (l : List T) : f (word (generator ℂ M q) l) = word t l := by
    simp only [word, map_list_prod, List.map_map, Function.comp_def, hfgen]
  let c := HeckeScalarExtensionR18.coefficientMap ℚ ℂ M param
  have hcgen (i : T) : c (generator ℚ M param i) = generator ℂ M q i :=
    HeckeScalarExtensionR18.coefficientMap_generator ℚ ℂ M param i
  have hcword (l : List T) :
      c (word (generator ℚ M param) l) = word (generator ℂ M q) l := by
    induction l with
    | nil => simp only [word_nil, map_one]
    | cons i l ih => rw [word_cons, map_mul, hcgen, ih, word_cons]
  let L := (f.toLinearMap.restrictScalars ℚ).comp c.toLinearMap
  obtain ⟨words, hwords, hLI⟩ := CarterReducedOperatorIndependenceR18.exists_independent_words
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen
  let v := HeckeReducedWordSpanningR18.reducedValue ℚ M param s words
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ :=
    CarterHeckeWordSpanningR18.span_reduced_eq_top
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ℚ param
      words (fun w => (hwords w).1) (fun w => (hwords w).2)
  have heval : L ∘ v = fun w => word t (words w) := by
    funext w
    exact (congrArg f (hcword (words w))).trans (hfword (words w))
  have hliImage : LinearIndependent ℚ (L ∘ v) := by
    rw [heval]
    exact (hLI A hA hnA).restrict_scalars' ℚ
  have hli : LinearIndependent ℚ v := LinearIndependent.of_comp L hliImage
  let B := Module.Basis.mk hli (by rw [hspan])
  refine ⟨B, ?_⟩
  intro l hl
  change (Module.Basis.mk hli (by rw [hspan])) (wordElement s l) = _
  rw [Module.Basis.mk_apply]
  exact CarterHeckeWordSpanningR18.reduced_word_eval
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ℚ param
    (words (wordElement s l)) l (hwords _).2 hl (hwords _).1

end Feit.CarterRationalHeckeBasisR18
