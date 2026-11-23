import Feit.CarterPrincipalLineTransferR20
import Feit.CarterRankOneRootSubgroupsR19

/-! The actual transfer kills both original rank-one root groups and hence
their generated subgroup. Its restriction bounds the SAME torus-line values
by the exponent |k|+1, without a finite inversion or arithmetic premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalTransferKernelR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPrincipalLineFusionR20 CarterPrincipalLineTransferR20

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hG1 : FullToReducedGeometry C)

include hBN hproduct hroot pin hG1 in
theorem generated_le_transfer_kernel (i : b.support) (lam : C.levi ∅ →* ℂˣ)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i)) :
    C.generatedRoots (C.rootsIn {i.val}) ≤
      (transferLine C hBN hproduct hgeo i lam).ker.map
        (C.parabolic b {i.val}).subtype := by
  let psi := transferLine C hBN hproduct hgeo i lam
  let K := psi.ker.map (C.parabolic b {i.val}).subtype
  have hconj : ∀ a : C.parabolic b {i.val}, ∀ u ∈ K,
      (a : G) * u * (a : G)⁻¹ ∈ K := by
    rintro a u ⟨v, hv, rfl⟩
    refine ⟨a * v * a⁻¹, ?_, rfl⟩
    change psi (a * v * a⁻¹) = 1
    change psi v = 1 at hv
    simp [map_mul, hv]
  have hpos : C.rootGroup i.val ≤ K := by
    have hr : C.rootGroup i.val ≤ C.radical b ∅ := by
      apply le_iSup_of_le i.val
      apply le_iSup_of_le
        (show b.IsPos i.val ∧ i.val ∉ C.rootsIn ∅ from
          ⟨b.isPos_of_mem_support i.property, by
            rw [CarterTorusPCoreR15.rootsIn_empty C]
            exact Set.notMem_empty _⟩)
      exact le_rfl
    intro u hu
    let v : C.radical b ∅ := ⟨u, hr hu⟩
    let x : C.parabolic b ∅ := Subgroup.inclusion le_sup_right v
    let y : C.parabolic b {i.val} :=
      Subgroup.inclusion (empty_parabolic_le C hBN hproduct i) x
    have hline : borelLine C hgeo lam x = 1 := by
      let hs := hgeo.full ∅ (Finset.empty_subset _)
      letI := hs.normal
      change lam (hs.projection (Subgroup.inclusion le_sup_right v)) = 1
      rw [show hs.projection (Subgroup.inclusion le_sup_right v) = 1 from
        ParabolicLeviProjectionR13.projection_radical _ _ _ _ _
          hs.disjoint hs.product v, map_one]
    have hy : psi y = 1 := by
      have ht := transferLine_restriction C hBN hproduct hroot hgeo pin hG1
        i lam hpair x
      rw [hline, one_pow] at ht
      exact ht
    exact ⟨y, hy, rfl⟩
  let n := C.representative (C.coxeter.simple i)
  have hn : n ∈ C.parabolic b {i.val} := by
    apply (CarterRankOneBruhatCellsR19.mem_parabolic_iff
      C hBN hproduct hroot pin hgeo i n).mpr
    right
    exact ⟨1, 1, by simp [n]⟩
  have hact : C.act (C.coxeter.simple i) i.val = P.reflectionPerm i.val i.val := by
    change RootCoxeterLengthR14.rootAction P C.rootWeyl
      (C.coxeter.simple i) i.val = _
    rw [RootCoxeterLengthR14.rootAction_simple P b C.coxeter C.rootWeyl C.simple_compat]
  have hneg : C.rootGroup (P.reflectionPerm i.val i.val) ≤ K := by
    rw [← hact, ← CarterMovingRootGroupsR15.rootGroup_conjugate C hBN hroot]
    rintro u ⟨v, hv, rfl⟩
    change n * v * n⁻¹ ∈ K
    exact hconj ⟨n, hn⟩ v (hpos hv)
  rw [CarterRankOneRootSubgroupsR19.generated_rank_one]
  exact sup_le hpos hneg

include hBN hproduct hroot hgeo pin hG1 in
theorem torus_intersection_power (i : b.support) (lam : C.levi ∅ →* ℂˣ)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i)) (t : C.levi ∅)
    (ht : (t : G) ∈ C.generatedRoots (C.rootsIn {i.val})) :
    lam t ^ (Fintype.card k + 1) = 1 := by
  let x : C.parabolic b ∅ := Subgroup.inclusion le_sup_left t
  let y : C.parabolic b {i.val} :=
    Subgroup.inclusion (empty_parabolic_le C hBN hproduct i) x
  have hm := generated_le_transfer_kernel C hBN hproduct hroot hgeo pin hG1
    i lam hpair ht
  obtain ⟨v, hv, he⟩ := hm
  have hey : v = y := Subtype.ext he
  have hy : transferLine C hBN hproduct hgeo i lam y = 1 := by
    rw [← hey]
    exact hv
  have hline : borelLine C hgeo lam x = lam t := by
    let hs := hgeo.full ∅ (Finset.empty_subset _)
    letI := hs.normal
    change lam (hs.projection (Subgroup.inclusion le_sup_left t)) = lam t
    rw [show hs.projection (Subgroup.inclusion le_sup_left t) = t from
      ParabolicLeviProjectionR13.projection_levi _ _ _ _ _
        hs.disjoint hs.product t]
  have htransfer := transferLine_restriction C hBN hproduct hroot hgeo pin hG1
    i lam hpair x
  rw [hline] at htransfer
  exact htransfer.symm.trans hy

end Feit.CarterPrincipalTransferKernelR20
