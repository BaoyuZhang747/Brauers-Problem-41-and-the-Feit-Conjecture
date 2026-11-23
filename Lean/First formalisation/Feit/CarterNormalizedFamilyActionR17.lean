import Feit.CarterIntrinsicGeneratorTransportR17
import Feit.CarterSimpleRayPermutationR17

/-! One SAME original corrected unit acts simultaneously on a normalized
finite simple-ray family. The unit is constructed even for an empty family;
positive ray indexing, generator conjugation and parameters are derived. -/
noncomputable section
open scoped Classical
namespace Feit.CarterNormalizedFamilyActionR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)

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
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem transport_family
    (T : Finset (X ⧸ C.rootSpan J))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho)
    (hT : ∀ q ∈ T, q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (hgen : ∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
      FinitePositiveConeGeneratorsR17.NonnegativeCombination T q)
    (hrays : ∀ q ∈ T, PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q)
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∀ A : T → Representation.IntertwiningMap R R, ∀ param : T → ℚ,
      (∀ i : T,
        A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
          (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
            (allBaseChoices C) J rho i (hTall i i.property))) ∧
        A i ≠ 0 ∧ 1 < param i ∧
        (A i).toLinearMap * (A i).toLinearMap =
          (((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap +
            ((param i : ℚ) : ℂ) • (1 : Module.End ℂ
              (Representation.coindV (C.parabolic b J).subtype X₀))) →
      ∃ Q : (Module.End ℂ CP)ˣ, ∃ tau : Equiv.Perm ↥T,
        Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
          (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
        ∀ i : T,
          (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
            c • (tau i : X ⧸ C.rootSpan J)) ∧
          Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
          param i = param (tau i) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  intro A param hA
  obtain ⟨Q, hQ, hQr, _⟩ := CarterOriginalCyclicExtensionR16.exists_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive r horder hweyl z hz
  obtain ⟨tau, htau, _⟩ := CarterSimpleRayPermutationR17.exists_unique_permutation
    C (hg) (allBaseChoices C) J hJ rho T hT hlin hgen hrays u hu hpositive
  refine ⟨Q, tau, hQ, hQr, ?_⟩
  intro i
  have hqi := hTall i i.property
  have htarget := CarterSourceExtremeTransportR17.relativeGamma_mapsTo
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      F J u hu rho Xi hext hqi
  have hspan : Submodule.span ℚ {relativeEquiv C J u hu (i : X ⧸ C.rootSpan J)} =
      Submodule.span ℚ {(tau i : X ⧸ C.rootSpan J)} := by
    obtain ⟨c, hc, he⟩ := htau i
    rw [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc.ne') _
  have hw := CarterGammaWeylCovarianceR17.chosenWeyl_eq_of_span_eq
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J hJ rho
    (relativeEquiv C J u hu i) (tau i) htarget (hTall (tau i) (tau i).property) hspan
  have hBs : A (tau i) ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J)
      (inflate (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho)
      (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
        (allBaseChoices C) J rho (relativeEquiv C J u hu i) htarget)) := by
    rw [hw]
    exact (hA (tau i)).1
  obtain ⟨Qi, hQi, _, hconj, hparam⟩ :=
    CarterIntrinsicGeneratorTransportR17.conjugate_generators
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hpositive i hqi (hrays i i.property)
      r horder hweyl z hz (A i) (A (tau i)) (hA i).1 (hA i).2.1
      hBs (hA (tau i)).2.1 (param i) (param (tau i))
      (hA i).2.2.1 (hA (tau i)).2.2.1 (hA i).2.2.2 (hA (tau i)).2.2.2
  have hsame : Qi = Q := Units.ext (hQi.trans hQ.symm)
  exact ⟨htau i, hsame ▸ hconj, hparam⟩

end Feit.CarterNormalizedFamilyActionR17
