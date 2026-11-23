import Feit.CarterRankOneSL2PreimageR19
import Feit.CarterPrincipalTorusKernelR19
import Feit.CarterLongestUniquenessR15
import Feit.CarterTorusPCoreR15

/-! Bind the same finite rank-one inversion to the original principal kernel.
The empty-subsystem wall is derived from the actual longest-choice axioms.
The matching SL2 homomorphism and its Weyl image in original N remain
explicit internal model data, not an added registered Carter input. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalSL2KernelR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRankOneRootSubgroupsR19 SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C)

theorem longest_empty : longest.value ∅ = 1 := by
  have h := longest.in_subgroup ∅ (Finset.empty_subset _)
  have hs : {w : D.W | ∃ a ∈ (∅ : Finset I),
      w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)} = ∅ := by
    ext w
    simp only [Finset.notMem_empty, false_and, exists_false, Set.mem_setOf_eq,
      Set.notMem_empty]
  rw [hs, Subgroup.closure_empty] at h
  exact Subgroup.mem_bot.mp h

theorem longest_singleton (i : b.support) :
    longest.value {i.val} = C.coxeter.simple i := by
  have hJ : ({i.val} : Finset I) ⊆ b.support := by
    intro a ha
    simpa only [Finset.mem_singleton.mp ha] using i.property
  have he : C.coxeter.simple i =
      C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i.val) := by
    apply C.rootWeyl.injective
    rw [C.simple_compat, MulEquiv.apply_symm_apply]
  apply CarterLongestUniquenessR15.reverser_unique C {i.val} hJ _ _
    (longest.in_subgroup {i.val} hJ)
    (Subgroup.subset_closure ⟨i.val, Finset.mem_singleton_self _, he⟩)
    (longest.reverses {i.val} hJ)
  intro a ha hp
  have hai := (positive_rank_one_iff C i a).mp ⟨hp, ha⟩
  rw [hai]
  change ¬ b.IsPos (RootCoxeterLengthR14.rootAction P C.rootWeyl
    (C.coxeter.simple i) i.val)
  rw [RootCoxeterLengthR14.rootAction_simple P b C.coxeter C.rootWeyl C.simple_compat]
  exact fun h => (CarterGalleryRootCertificatesR14.reflected_self_pos_iff P b i.val).mp h
    (b.isPos_of_mem_support i.property)

theorem standardWall_empty (i : b.support) :
    standardWall C longest ∅ i.val = C.coxeter.simple i := by
  simp only [standardWall, Finset.insert_empty,
    longest_singleton C longest i, longest_empty C longest, mul_one]

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C) (i : b.support)
  (φ : Matrix.SpecialLinearGroup (Fin 2) k →* G)
  (hupper : (φ.comp upperHom).range = C.rootGroup i.val)
  (hlower : (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val))
  (hN : φ weyl ∈ D.N)

include hBN pin hproduct hroot hgeo hupper hlower hN in
theorem kernel_of_order_five (lam : C.levi ∅ →* ℂˣ)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (standardWall C longest ∅ i.val))
    (horder : orderOf lam = 5) :
    ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert i.val ∅)) → lam t = 1 := by
  apply CarterPrincipalTorusKernelR19.kernel_of_order_five C longest i.val lam hpair horder
  intro t ht
  rw [standardWall_empty C longest i]
  apply CarterRankOneSL2PreimageR19.representative_inverts
    C hBN pin hproduct hroot hgeo i φ hupper hlower hN t
  · simpa only [CarterTorusPCoreR15.levi_empty C] using t.property
  · simpa only [Finset.insert_empty] using ht

end Feit.CarterPrincipalSL2KernelR19
