import Feit.CarterDistinguishedDoubleCosetR17
import Feit.CarterBruhatCoverageR15
import Feit.CarterSimpleLiftLeviR16
import Feit.CoinducedDoubleCosetDecompositionR16

/-! Every actual original parabolic double coset has a distinguished Weyl
representative. Subsystem factors lift into the SAME Levi; the chosen section's
torus defect is retained explicitly. No multiplicative section or cell premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterDistinguishedGroupCellsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLongestConjugationR15 CarterPositiveLeviUR15
open CarterDistinguishedDoubleCosetR17 CoinducedDoubleCosetDecompositionR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)

include hBN hproduct in
theorem B_le_parabolic (J : Finset I) : D.B ≤ C.parabolic b J := by
  have hU : D.U ≤ C.parabolic b J := by
    rw [← positiveLeviU_sup_radical C hBN hproduct J]
    exact sup_le_sup_right (positiveLeviU_le_levi C J) _
  intro x hx
  obtain ⟨u, t, he⟩ := hBN.split_product ⟨x, hx⟩
  change x = (u : G) * (t : G) at he
  rw [he]
  exact (C.parabolic b J).mul_mem (hU u.property)
    (CarterRepresentativeDefectR15.torus_le_parabolic C J t.property)

include hBN hproduct in
theorem exists_representative_cell (J : Finset I) (g : G) :
    ∃ w : D.W, cellOf (C.parabolic b J) g =
      cellOf (C.parabolic b J) (C.representative w) := by
  obtain ⟨w, u, v, hg⟩ := CarterBruhatCoverageR15.bruhat_representative_coverage C hBN g
  exact ⟨w, (cell_eq_iff _ _ _).mpr
    ⟨⟨u, B_le_parabolic C hBN hproduct J u.property⟩,
      ⟨v, B_le_parabolic C hBN hproduct J v.property⟩, hg⟩⟩

variable (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : StandardLeviSplits C)

include hBN hproduct hroot pin hgeo in
theorem representative_mem_parabolic (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ subsystem C J) :
    C.representative w ∈ C.parabolic b J := by
  apply (show C.levi J ≤ C.parabolic b J from le_sup_left)
  apply CarterSimpleLiftLeviR16.normalizer_mem_levi C hBN hroot pin hproduct hgeo
    J hJ (C.lift w)
  simpa only [C.lift_quotient] using hw

include hBN hproduct hroot pin hgeo in
theorem cell_eq_of_weyl_double_coset (J : Finset I) (hJ : J ⊆ b.support)
    (w x : D.W) (hx : inDoubleCoset C J J w x) :
    cellOf (C.parabolic b J) (C.representative x) =
      cellOf (C.parabolic b J) (C.representative w) := by
  obtain ⟨u, hu, v, hv, hx⟩ := hx
  have hq : QuotientGroup.mk' (D.B.subgroupOf D.N)
      (C.lift u * C.lift w * C.lift v) = x := by
    rw [map_mul, map_mul, C.lift_quotient, C.lift_quotient, C.lift_quotient, hx]
  obtain ⟨t, ht⟩ := CarterRepresentativeDefectR15.exists_torus_factor C
    (C.lift u * C.lift w * C.lift v) x hq
  change C.representative u * C.representative w * C.representative v =
    C.representative x * (t : G) at ht
  have hleft := representative_mem_parabolic C hBN hproduct hroot pin hgeo J hJ u hu
  have hright := representative_mem_parabolic C hBN hproduct hroot pin hgeo J hJ v hv
  have htP := CarterRepresentativeDefectR15.torus_le_parabolic C J t.property
  apply (cell_eq_iff _ _ _).mpr
  refine ⟨⟨C.representative u, hleft⟩,
    ⟨C.representative v * (t : G)⁻¹,
      (C.parabolic b J).mul_mem hright ((C.parabolic b J).inv_mem htP)⟩, ?_⟩
  change C.representative x = C.representative u * C.representative w *
    (C.representative v * (t : G)⁻¹)
  calc
    C.representative x = (C.representative x * (t : G)) * (t : G)⁻¹ :=
      (mul_inv_cancel_right _ _).symm
    _ = (C.representative u * C.representative w * C.representative v) * (t : G)⁻¹ :=
      congrArg (fun z : G => z * (t : G)⁻¹) ht.symm
    _ = _ := mul_assoc _ _ _

include hBN hproduct hroot pin hgeo in
theorem exists_distinguished_cell (J : Finset I) (hJ : J ⊆ b.support) (g : G) :
    ∃ w : D.W, cellOf (C.parabolic b J) g =
      cellOf (C.parabolic b J) (C.representative w) ∧
      (∀ a ∈ J, b.IsPos (C.act w a)) ∧
      (∀ a ∈ J, b.IsPos (C.act w⁻¹ a)) := by
  obtain ⟨z, hz⟩ := exists_representative_cell C hBN hproduct J g
  obtain ⟨w, hw, _, hpos, hinv⟩ := exists_minimal_positive C J J hJ hJ z
  exact ⟨w, hz.trans
    (cell_eq_of_weyl_double_coset C hBN hproduct hroot pin hgeo J hJ z w hw).symm,
    hpos, hinv⟩

end Feit.CarterDistinguishedGroupCellsR17
