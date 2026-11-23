import Feit.CarterOriginalCoefficientBasisR17
import Feit.CarterProjectiveSimpleProductR24

/-! Positive relative simple steps multiply projectively in one actual original
Weyl support basis. The geometric sign condition replaces ambient additivity;
coefficient units, product-pair membership and the nonzero scalar are derived.
The raw projective product requires no rational square-root normalization. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveSimpleBasisR24
open Representation CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CarterCoefficientProductDefectR17 CarterProductCoefficientUnitR17
open CarterRepresentativeDefectR15
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_support_basis_simple_product {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hcusp : Cuspidal C J rho) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    ∃ B : Module.Basis {w : D.W // pairStabilizes C J rho w} ℂ
      (CoinducedSupportBasisR17.End (C.parabolic b J) Z),
      (∀ (w : {w : D.W // pairStabilizes C J rho w}) x y,
        cellOf (C.parabolic b J) x ≠ cellOf (C.parabolic b J) (C.representative w) →
          kernel (C.parabolic b J) Z (B w) x y = 0) ∧
      ∀ (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho),
        ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q →
        ∀ v : {v : D.W // pairStabilizes C J rho v},
          (relativeEquiv C J v v.property.1).symm q ∈
            positiveRelativeGamma C hgeo longest J rho →
          ∃ hp : pairStabilizes C J rho
              (chosenWeyl C hBN hroot hgeo longest J rho q hq * (v : D.W)),
            ∃ r : ℂˣ,
              (B ⟨chosenWeyl C hBN hroot hgeo longest J rho q hq,
                chosen_pair C hBN hroot hgeo longest J rho q hq⟩).comp (B v) =
              (r : ℂ) • B ⟨chosenWeyl C hBN hroot hgeo longest J rho q hq * (v : D.W), hp⟩ := by
  let geo := standardGeometry C hgeo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  obtain ⟨B, hs, hcoef⟩ := CarterOriginalCoefficientBasisR17.exists_coefficient_basis
    C hBN hproduct hcomm hroot geo pin J hJ rho hcusp
  refine ⟨B, hs, ?_⟩
  intro q hq hext v hpos
  let s := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hsPair := chosen_pair C hBN hroot hgeo longest J rho q hq
  obtain ⟨T, hT, hBT⟩ := hcoef ⟨s, hsPair⟩
  obtain ⟨S, hS, hBS⟩ := hcoef v
  obtain ⟨t, ht, hU⟩ := exists_corrected_product_unit C hBN hroot J s v hsPair.1 v.property.1
    (C.lift s) (C.lift v) (C.lift_quotient s) (C.lift_quotient v) rho T S hT hS
  let U : (Module.End ℂ (Fin d → ℂ))ˣ :=
    (T * S) * rho.asGroupHom (Subgroup.inclusion (torus_le_levi C J) t)⁻¹
  have hrep := product_representative_mem_normalizer C hBN hroot J s v hsPair.1 v.property.1
  have hUc : ∀ l x, U.val (rho (inverseLeviAction (C.levi J)
      (C.representative (s * (v : D.W))) hrep l) x) = rho l (U.val x) := hU
  have hsv : C.imageSimple (s * (v : D.W)) J = J := by
    rw [CarterAdditiveGalleryR15.imageSimple_mul, v.property.1, hsPair.1]
  have hp : pairStabilizes C J rho (s * (v : D.W)) := by
    by_contra hn
    apply CarterOriginalUnstableCellR17.inverse_character_unstable C J rho
      (s * (v : D.W)) hsv hn hrep
    exact CarterCoefficientSchurR15.character_fixed (C.levi J) rho
      (C.representative (s * (v : D.W))) hrep U hUc
  obtain ⟨Q, hQ, hBQ⟩ := hcoef ⟨s * (v : D.W), hp⟩
  obtain ⟨r, hmul⟩ :=
    CarterProjectiveSimpleProductR24.exists_scalar_product C hBN hroot hgeo longest
      htwo hunramified hequal pin hproduct hcomm hstruct hG1Sig hG2Sig J hJ rho hcusp
      q hq hext v v.property hpos (C.lift s) (C.lift v)
      (C.lift_quotient s) (C.lift_quotient v) T S Q hT hS hQ
  refine ⟨hp, r, ?_⟩
  rw [hBT, hBS, hBQ]
  exact hmul

end Feit.CarterProjectiveSimpleBasisR24
