import Feit.CarterRelativeWallSignR15

/-! Select a genuine relative-wall root from an actual nonidentity transporter
of original simple subsets. The negative inverse image is derived from a
Coxeter left descent. Whole relative-wall length reduction is separate. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRelativeWallDescentR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open RootCoxeterLengthR14 CarterRelativeWallSignR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_outside_descent (J K : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ≠ 1) (himage : C.imageSimple w J = K) :
    ∃ a : I, a ∈ b.support ∧ a ∉ K ∧ ¬ b.IsPos (C.act w⁻¹ a) := by
  obtain ⟨i, hi⟩ := C.coxeter.exists_leftDescent_of_ne_one hw
  have hright := (C.coxeter.isRightDescent_inv_iff).mpr hi
  have hn : ¬ b.IsPos (C.act w⁻¹ i) := by
    change ¬ b.IsPos (rootAction P C.rootWeyl w⁻¹ i)
    apply (negative_iff_length_mul_reflection_lt P b C.coxeter C.rootWeyl
      C.simple_compat w⁻¹ i (b.isPos_of_mem_support i.property)).mpr
    rw [rootReflection_simple P b C.coxeter C.rootWeyl C.simple_compat]
    exact hright
  refine ⟨i, i.property, ?_, hn⟩
  intro hiK
  have hiImage : (i : I) ∈ C.imageSimple w J := himage.symm ▸ hiK
  change (i : I) ∈ J.map (C.act w).toEmbedding at hiImage
  obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hiImage
  have hback : C.act w⁻¹ (i : I) = a := by
    have h := congrArg (C.act w⁻¹) hea
    simpa [RootCoordinates.act] using h.symm
  apply hn
  rw [hback]
  exact b.isPos_of_mem_support (hJ ha)

theorem exists_wall_signs (longest : StandardLongestChoices C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : w ≠ 1) (himage : C.imageSimple w J = K) :
    ∃ a : I, a ∈ b.support ∧ a ∉ K ∧
      ¬ b.IsPos (C.act w⁻¹ a) ∧
      ¬ b.IsPos (C.act (standardWall C longest K a) a) := by
  obtain ⟨a, ha, haK, hn⟩ := exists_outside_descent C J K hJ w hw himage
  exact ⟨a, ha, haK, hn, standardWall_negative C longest K hK a ha haK⟩

end Feit.CarterRelativeWallDescentR15
