import Feit.CarterIntrinsicPositiveGeneratorR17
import Feit.CarterOriginalExtremePositiveConjugateR17
import Feit.CarterSourceExtremeTransportR17

/-! The SAME original corrected D conjugates intrinsic positive generators.
Both generators may be given arbitrarily with their intrinsic characterization;
their existence is supplied by the original extreme-generator theorem. -/
noncomputable section
open scoped Classical
namespace Feit.CarterIntrinsicGeneratorTransportR17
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
theorem conjugate_generators
    (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
      (allBaseChoices C) J rho)
    (hray : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) J rho) q)
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    let v := chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
      (allBaseChoices C) J rho q hq
    let hq' := CarterSourceExtremeTransportR17.relativeGamma_mapsTo
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
        F J u hu rho Xi hext hq
    let w := chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
      (allBaseChoices C) J rho (relativeEquiv C J u hu q) hq'
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∀ A B : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b J) X₀ (C.representative v) → A ≠ 0 →
      B ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b J) X₀ (C.representative w) → B ≠ 0 →
      ∀ qa qb : ℚ, 1 < qa → 1 < qb →
      A.toLinearMap * A.toLinearMap = ((qa : ℂ) - 1) • A.toLinearMap +
        (qa : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) →
      B.toLinearMap * B.toLinearMap = ((qb : ℂ) - 1) • B.toLinearMap +
        (qb : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) →
      ∃ Q : (Module.End ℂ CP)ˣ,
        Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
          (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
        Q.val.comp (A.toLinearMap.comp Q.inv) = B.toLinearMap ∧ qa = qb := by
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  let v := chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho q hq
  have hp := chosen_pair C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho q hq
  have hq' := CarterSourceExtremeTransportR17.relativeGamma_mapsTo
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      F J u hu rho Xi hext hq
  have hray' := (CarterSourceExtremeTransportR17.transported_extreme_and_gamma
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      F J u hu rho Xi hext hpositive q hq hray).2
  let w := chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho (relativeEquiv C J u hu q) hq'
  have hw : w = u * v * u⁻¹ :=
    CarterSourceExtremeTransportR17.chosenWeyl_conjugate
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
        F J u hu rho Xi hext hJ q hq
  let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
  let R := Representation.coind (C.parabolic b J).subtype X₀
  dsimp only
  intro A B hAs hAn hBs hBn qa qb ha hb hAq hBq
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  have unique (x : X ⧸ C.rootSpan J)
      (hx : x ∈ relativeGamma C (hg) (allBaseChoices C) J rho)
      (hex : PositiveExtremeRayR17.ExtremePositiveRay
        (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) x) :=
    CarterIntrinsicPositiveGeneratorR17.exists_unique_generator
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
      (hG1 hstruct) (hG2 hstruct) J hJ rho hirr hcusp x hx hex z hz
  obtain ⟨g₀, hg₀, huniq₀⟩ := unique q hq hray
  obtain ⟨g₁, hg₁, huniq₁⟩ := unique (relativeEquiv C J u hu q) hq' hray'
  obtain ⟨S0, hS0, _, hEne, _⟩ :=
    CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
      C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct)
      (standardGeometry C (hg)) pin J hJ rho v hp (orderOf v) (pow_orderOf_eq_one v)
  let E : Representation.IntertwiningMap R R :=
    coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
      rho (C.representative v)
      (representative_mem_normalizer C hstruct.2.2.2.2.1 (hroot hstruct) J rho v hp) S0.val hS0
  obtain ⟨alpha, halpha, hqa⟩ := hq
  obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := halpha
  have hv : v = wall C (allBaseChoices C) base J alpha := by
    subst q
    exact CarterActualWallWeylR17.chosenWeyl_eq_wall
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J hJ rho
      base alpha ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
  have hv2 : v ^ 2 = 1 := by simpa only [hv] using hsquare
  have hralpha : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) (relativeRoot C J alpha) := by
    simpa only [hqa] using hray
  obtain ⟨t, ht, Q, hQ, hQr, S, hS, hSp, hEn, beta, hnorm, hconj, hunit⟩ :=
    CarterOriginalExtremePositiveConjugateR17.exists_extreme_positive_conjugate
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2 F J hJ
      base alpha haJ hbase u v hu hv hv2 rho hirr hcusp hp hunequal hralpha
      Xi hext hpositive S0 hS0 r horder hweyl z hz
  have hp' := CarterSourceConjugatePairR16.pairStabilizes_conjugate
    C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext v hp
  let E' : Representation.IntertwiningMap R R :=
    coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
      rho (C.representative (u * v * u⁻¹))
      (representative_mem_normalizer C hstruct.2.2.2.2.1 (hroot hstruct) J rho
        (u * v * u⁻¹) hp') S.val hS
  have hEs : E ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) X₀ (C.representative v) :=
    CarterCoefficientSupportSpaceR16.coefficient_mem _ _ _ _ _ _ _ _ _ _ S0 hS0
  have hE's : E' ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) X₀ (C.representative w) := by
    rw [hw]
    exact CarterCoefficientSupportSpaceR16.coefficient_mem _ _ _ _ _ _ _ _ _ _ S hS
  have hEne' : E ≠ 0 := hEne
  have hsource : (A, qa) = (t.1 • E, t.2) :=
    (huniq₀ (A, qa) ⟨hAs, hAn, ha, hAq⟩).trans
      (huniq₀ (t.1 • E, t.2)
        ⟨Submodule.smul_mem _ _ hEs, smul_ne_zero ht.1 hEne', ht.2.1, ht.2.2⟩).symm
  have htarget : (B, qb) = (beta • E', t.2) :=
    (huniq₁ (B, qb) ⟨hBs, hBn, hb, hBq⟩).trans
      (huniq₁ (beta • E', t.2)
        ⟨Submodule.smul_mem _ _ hE's, smul_ne_zero hnorm.1 hEn,
          hnorm.2.1, hnorm.2.2⟩).symm
  refine ⟨Q, hQ, hQr, ?_, (congrArg Prod.snd hsource).trans (congrArg Prod.snd htarget).symm⟩
  have hA : A.toLinearMap = t.1 • E.toLinearMap :=
    congrArg Representation.IntertwiningMap.toLinearMap (congrArg Prod.fst hsource)
  have hB : B.toLinearMap = beta • E'.toLinearMap :=
    congrArg Representation.IntertwiningMap.toLinearMap (congrArg Prod.fst htarget)
  rw [hA, hB]
  exact hconj

end Feit.CarterIntrinsicGeneratorTransportR17
