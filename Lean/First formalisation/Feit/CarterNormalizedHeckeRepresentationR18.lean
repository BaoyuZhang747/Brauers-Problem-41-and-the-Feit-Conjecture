import Feit.CarterNormalizedOperatorBraidR18
import Feit.CarterReducedOperatorIndependenceR18
import Feit.CarterReducedOperatorBasisR18
import Feit.CarterHeckeWordSpanningR18
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Feit.HeckeEvaluationAlgebraR18

/-! The actual normalized support operators realize the literal complex
Hecke presentation faithfully. Under the original whole-reflection premise,
its image is exactly the original intertwiner commutant. -/
noncomputable section
open scoped Classical
namespace Feit.CarterNormalizedHeckeRepresentationR18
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

theorem exists_faithful_realization {p : ℕ} (hBN : SplitBNAxioms C p)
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
      ∃ f : CoxeterHeckePresentationR2.Algebra ℂ M (fun i => (param i : ℂ)) →ₐ[ℂ]
          Module.End ℂ (coindV (C.parabolic b J).subtype Z),
        (∀ i, f (generator ℂ M (fun i => (param i : ℂ)) i) = (A i).toLinearMap) ∧
        Function.Injective f ∧
        ((∀ w : D.W, pairStabilizes C J rho w ↔
          w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup C hBN hroot hgeo longest J rho) →
          LinearMap.range f.toLinearMap =
            LinearMap.range (IntertwiningMap.toLinearMapl
              (ρ := coind (C.parabolic b J).subtype Z)
              (σ := coind (C.parabolic b J).subtype Z))) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s M A hA hnA param hparam hquad hind
  let t := fun i : T => (A i).toLinearMap
  let q := fun i : T => (param i : ℂ)
  have hp (i : T) :
      (t i - algebraMap ℂ (Module.End ℂ (coindV (C.parabolic b J).subtype Z)) (q i)) *
        (t i + 1) = 0 := by
    exact HeckeEvaluationAlgebraR18.quadratic_relation (t i) (q i) (hquad i)
  have hb (i j : T) :
      word t (CoxeterSystem.braidWord M i j) =
        word t (CoxeterSystem.braidWord M j i) := by
    have hh := (CarterNormalizedOperatorBraidR18.alternating_eq
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
      hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen
      A hA hnA param hparam hquad hind i j).1
    change word t (CoxeterSystem.alternatingWord i j (M i j)) =
      word t (CoxeterSystem.alternatingWord j i (M i j)) at hh
    change word t (CoxeterSystem.alternatingWord i j (M i j)) =
      word t (CoxeterSystem.alternatingWord j i (M j i))
    rw [(M).symmetric j i]
    exact hh
  let f := evaluate ℂ M q t hp hb
  have hfgen (i : T) : f (generator ℂ M q i) = t i :=
    evaluate_generator ℂ M q t hp hb i
  have hfword (l : List T) : f (word (generator ℂ M q) l) = word t l := by
    simp only [word, map_list_prod, List.map_map, Function.comp_def, hfgen]
  obtain ⟨words, hwords, hLI⟩ := CarterReducedOperatorIndependenceR18.exists_independent_words
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen
  let v := HeckeReducedWordSpanningR18.reducedValue ℂ M q s words
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    CarterHeckeWordSpanningR18.span_reduced_eq_top
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ℂ q
      words (fun w => (hwords w).1) (fun w => (hwords w).2)
  have heval : f.toLinearMap ∘ v = fun w => word t (words w) :=
    funext (fun w => hfword (words w))
  have hinj : Function.Injective f := by
    change Function.Injective f.toLinearMap
    apply HeckeEvaluationAlgebraR18.injective_of_span f.toLinearMap v hspan
    rw [heval]
    exact hLI A hA hnA
  refine ⟨f, hfgen, hinj, ?_⟩
  intro hwhole
  obtain ⟨B, hB⟩ := CarterReducedOperatorBasisR18.exists_basis_of_whole
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen hwhole
    words (fun w => (hwords w).1) (fun w => (hwords w).2) A hA hnA
  let L := IntertwiningMap.toLinearMapl
    (ρ := coind (C.parabolic b J).subtype Z) (σ := coind (C.parabolic b J).subtype Z)
  have hbval : L ∘ B = fun w => word t (words w) := funext hB
  have hfrange : LinearMap.range f.toLinearMap =
      Submodule.span ℂ (Set.range (fun w => word t (words w))) := by
    rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span, ← Set.range_comp, heval]
  have hLrange : LinearMap.range L =
      Submodule.span ℂ (Set.range (fun w => word t (words w))) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, ← Set.range_comp, hbval]
  exact hfrange.trans hLrange.symm

end Feit.CarterNormalizedHeckeRepresentationR18
