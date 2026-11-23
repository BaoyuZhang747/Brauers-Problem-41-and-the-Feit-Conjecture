import Feit.CarterOriginalCoefficientBasisR17
import Feit.CarterCoefficientProductScalarR17

/-! Actual length-additive products in the same original Weyl support basis.
Product-pair membership and the nonzero structure scalar are proved from
the exposed coefficient units. No coherent normalization is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalBasisProductR17
open Representation CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CarterCoefficientProductDefectR17 CarterRepresentativeDefectR15
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
  (hcusp : Cuspidal C J rho)

include hBN hproduct hcomm hroot pin hcusp in
theorem exists_support_basis_product (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    ∃ B : Module.Basis {w : D.W // pairStabilizes C J rho w} ℂ
      (CoinducedSupportBasisR17.End (C.parabolic b J) Z),
      (∀ (w : {w : D.W // pairStabilizes C J rho w}) x v,
        cellOf (C.parabolic b J) x ≠ cellOf (C.parabolic b J) (C.representative w) →
          kernel (C.parabolic b J) Z (B w) x v = 0) ∧
      ∀ u v : {w : D.W // pairStabilizes C J rho w},
        C.coxeter.length ((u : D.W) * (v : D.W)) =
          C.coxeter.length (u : D.W) + C.coxeter.length (v : D.W) →
        ∃ hp : pairStabilizes C J rho ((u : D.W) * (v : D.W)), ∃ c : ℂˣ,
          (B u).comp (B v) = (c : ℂ) • B ⟨(u : D.W) * (v : D.W), hp⟩ := by
  classical
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨B, hs, hcoef⟩ := CarterOriginalCoefficientBasisR17.exists_coefficient_basis
    C hBN hproduct hcomm hroot hgeo pin J hJ rho hcusp
  refine ⟨B, hs, ?_⟩
  intro u v hlen
  obtain ⟨T, hT, hBT⟩ := hcoef u
  obtain ⟨S, hS, hBS⟩ := hcoef v
  obtain ⟨t, ht, hU, hop⟩ := coefficientThetaMap_comp_chosen C hBN hroot hgeo hstruct
    hG1Sig hG2Sig J hJ u v u.property.1 v.property.1 hlen
    (C.lift u) (C.lift v) (C.lift_quotient u) (C.lift_quotient v) rho T.val S.val hT hS
  let U : (Module.End ℂ (Fin d → ℂ))ˣ :=
    (T * S) * rho.asGroupHom (Subgroup.inclusion (torus_le_levi C J) t)⁻¹
  have hrep := product_representative_mem_normalizer C hBN hroot J u v
    u.property.1 v.property.1
  have hUc : ∀ l x, U.val (rho (inverseLeviAction (C.levi J)
      (C.representative ((u : D.W) * (v : D.W))) hrep l) x) = rho l (U.val x) := hU
  have hwv : C.imageSimple ((u : D.W) * (v : D.W)) J = J := by
    rw [CarterAdditiveGalleryR15.imageSimple_mul, v.property.1, u.property.1]
  have hp : pairStabilizes C J rho ((u : D.W) * (v : D.W)) := by
    by_contra hn
    apply CarterOriginalUnstableCellR17.inverse_character_unstable C J rho
      ((u : D.W) * (v : D.W)) hwv hn hrep
    exact CarterCoefficientSchurR15.character_fixed (C.levi J) rho
      (C.representative ((u : D.W) * (v : D.W))) hrep U hUc
  obtain ⟨Q, hQ, hBQ⟩ := hcoef ⟨(u : D.W) * (v : D.W), hp⟩
  obtain ⟨t', ht', c, hunit, hmul⟩ := CarterCoefficientProductScalarR17.exists_scalar_product
    C hBN hroot hgeo hstruct hG1Sig hG2Sig J hJ u v u.property.1 v.property.1 hlen
    (C.lift u) (C.lift v) (C.lift_quotient u) (C.lift_quotient v) rho T S Q hT hS hQ
  refine ⟨hp, c, ?_⟩
  rw [hBT, hBS, hBQ]
  exact hmul

end Feit.CarterOriginalBasisProductR17
