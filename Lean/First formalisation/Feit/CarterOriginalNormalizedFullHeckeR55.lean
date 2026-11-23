import Feit.CarterOriginalNormalizedHeckeInputR28
import Feit.CarterProjectiveReducedBasisR24
import Feit.HeckeIntertwinerScalarDescentR18
import Feit.HeckeEvaluationAlgebraR18

/-! The prescribed normalized supported family gives its full original
commutant realization. The SAME reduced words span the abstract quotient
and form the retained projective operator basis. No rational square root,
replacement family, full-algebra equivalence or generator equation is an input. -/
noncomputable section
open scoped Classical
set_option Elab.async false
namespace Feit.CarterOriginalNormalizedFullHeckeR55
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterRelativeActionR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterOriginalNormalizedHeckeInputR28 CoxeterHeckePresentationR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_same_full_realization {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hstruct : StructuralDomain C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
    (hcusp : Cuspidal C J rho)
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup C hBN hroot hgeo longest J rho)
    (A : T → IntertwiningMap
      (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho)
      (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho))
    (param : T → ℚ)
    (hSource : NormalizedSupportedFamily C hBN hroot hgeo longest J hJ rho T hT hlin A param) :
    ∃ Phi : CoxeterHeckePresentationR2.Algebra ℂ
        (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
        (fun i : T => (param i : ℂ)) ≃ₐ[ℂ]
        IntertwiningMap
          (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho)
          (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho),
      ∀ i : T, Phi (generator ℂ
        (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
        (fun j : T => (param j : ℂ)) i) = A i := by
  let geo := standardGeometry C hgeo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  let R := CarterOriginalCommutantInterfaceR25.action C geo J hJ rho
  let s := simple C hBN hroot hgeo longest J rho T hT
  let hs := simple_square C hBN hroot hgeo longest J rho T hT
  let M := CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
  let q : T → ℂ := fun i => (param i : ℂ)
  obtain ⟨hA, hnA, _hpositive, hquad, _hLI, hbraid⟩ := hSource
  have hpoly (i : T) :
      ((A i).toLinearMap - algebraMap ℂ
          (Module.End ℂ (CarterOriginalCommutantInterfaceR25.carrier C geo J hJ rho)) (q i)) *
        ((A i).toLinearMap + 1) = 0 :=
    HeckeEvaluationAlgebraR18.quadratic_relation (A i).toLinearMap (q i) (hquad i)
  let f := HeckeIntertwinerScalarDescentR18.evaluation ℂ M q R A hpoly hbraid
  have hfgen (i : T) : f (generator ℂ M q i) = A i :=
    HeckeIntertwinerScalarDescentR18.evaluation_generator ℂ M q R A hpoly hbraid i
  choose words hword hlen using (fun w : generated s => exists_reduced s hs w)
  have hred (w : generated s) : IsReduced s hs (words w) := by
    change length s hs (wordElement s (words w)) = (words w).length
    rw [hword]
    exact (hlen w).symm
  obtain ⟨B, hB⟩ := CarterProjectiveReducedBasisR24.exists_basis_of_whole
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1 hG2 J hJ rho hcusp T hT hext hgen hwhole words hword hred A hA hnA
  let v := HeckeReducedWordSpanningR18.reducedValue ℂ M q s words
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    CarterHeckeWordSpanningR18.span_reduced_eq_top
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen ℂ q words hword hred
  have hfword (l : List T) :
      (f (word (generator ℂ M q) l)).toLinearMap =
        word (fun i => (A i).toLinearMap) l := by
    induction l with
    | nil =>
      simpa only [word_nil, map_one] using
        (show (1 : IntertwiningMap R R).toLinearMap = 1 from rfl)
    | cons i l ih =>
      rw [word_cons, map_mul, hfgen, word_cons]
      change (A i).toLinearMap * (f (word (generator ℂ M q) l)).toLinearMap = _
      rw [ih]
  have heval : f.toLinearMap ∘ v = B := by
    funext w
    apply IntertwiningMap.ext
    exact (hfword (words w)).trans (hB w).symm
  have hinj : Function.Injective f := by
    apply HeckeEvaluationAlgebraR18.injective_of_span f.toLinearMap v hspan
    rw [heval]
    exact B.linearIndependent
  have hfull : LinearMap.range f.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span, ← Set.range_comp, heval]
    exact B.span_eq
  refine ⟨AlgEquiv.ofBijective f ⟨hinj, LinearMap.range_eq_top.mp hfull⟩, ?_⟩
  exact hfgen

end Feit.CarterOriginalNormalizedFullHeckeR55
