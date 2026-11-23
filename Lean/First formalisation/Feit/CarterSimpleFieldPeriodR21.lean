import Feit.CarterSplitFieldPeriodR21
import Feit.CarterLiftAveragesR15
import Feit.CarterInversionGeneratedR15
import Mathlib.GroupTheory.Subgroup.Simple

/-! In the same simple ambient group, the original root subgroups generate
the whole group. The actual pinned field degree therefore annihilates the
original field automorphism of the group. Simplicity and an actual root index
remain explicit; no generation equality or field-cardinality exponent is an
additional premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSimpleFieldPeriodR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hproduct : ReducedWordProduct C)

include hBN hroot hproduct in
theorem generatedRoots_univ_normal : (C.generatedRoots Set.univ).Normal := by
  let H := C.generatedRoots Set.univ
  have hT : D.T ≤ Subgroup.normalizer H := by
    intro t ht
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    exact CarterLiftAveragesR15.torus_conjugate_generatedRoots C hBN ⟨t, ht⟩ Set.univ
  have hU : D.U ≤ H := by
    rw [CarterInversionGeneratedR15.U_eq_generated_positive C hBN hproduct]
    exact iSup_le fun a => iSup_le fun _ =>
      le_iSup_of_le a (le_iSup_of_le (Set.mem_univ a) le_rfl)
  have hB : D.B ≤ Subgroup.normalizer H := by
    intro x hx
    obtain ⟨u, t, hxt⟩ := hBN.split_product ⟨x, hx⟩
    change x = (u : G) * (t : G) at hxt
    have hu : (u : G) ∈ Subgroup.normalizer (H : Set G) :=
      H.le_normalizer (hU u.property)
    have ht : (t : G) ∈ Subgroup.normalizer (H : Set G) := hT t.property
    have hmul : (u : G) * (t : G) ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normalizer (H : Set G)).mul_mem hu ht
    exact hxt.symm ▸ hmul
  have hN : D.N ≤ Subgroup.normalizer H := by
    intro x hx
    let a : D.N := ⟨x, hx⟩
    let w : D.W := QuotientGroup.mk' (D.B.subgroupOf D.N) a
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change C.conjugate (a : G) H = H
    rw [CarterLiftAveragesR15.conjugate_lift C H hT a w rfl]
    change C.conjugate (C.representative w) (C.generatedRoots Set.univ) =
      C.generatedRoots Set.univ
    rw [CarterMovingRootGroupsR15.generatedRoots_conjugate C hBN hroot]
    have himage : C.act w '' Set.univ = Set.univ := by
      ext z
      constructor
      · intro _; exact Set.mem_univ z
      · intro _
        exact ⟨(C.act w).symm z, Set.mem_univ _, (C.act w).apply_symm_apply z⟩
    rw [himage]
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hBN.generated]
  exact sup_le hB hN

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include pin in
theorem generatedRoots_univ_ne_bot (a : I) : C.generatedRoots Set.univ ≠ ⊥ := by
  intro hbot
  have hx : pin.x a (Multiplicative.ofAdd (1 : k)) ∈ C.rootGroup a := by
    rw [← pin.range_eq a]
    exact ⟨Multiplicative.ofAdd (1 : k), rfl⟩
  have hle : C.rootGroup a ≤ C.generatedRoots Set.univ :=
    le_iSup_of_le a (le_iSup_of_le (Set.mem_univ a) le_rfl)
  have hone : pin.x a (Multiplicative.ofAdd (1 : k)) = 1 := by
    simpa only [hbot, Subgroup.mem_bot] using hle hx
  have hv : pin.x a (Multiplicative.ofAdd (1 : k)) = pin.x a 1 := by
    simpa only [map_one] using hone
  have h10 := pin.injective a hv
  change (1 : k) = 0 at h10
  exact one_ne_zero h10

variable [IsSimpleGroup G]

include hBN hroot hproduct pin in
theorem generatedRoots_univ_eq_top (a : I) : C.generatedRoots Set.univ = ⊤ :=
  (generatedRoots_univ_normal C hBN hroot hproduct).eq_bot_or_eq_top.resolve_left
    (generatedRoots_univ_ne_bot C pin a)

variable (F : FieldAction C pin)

include hBN hroot hproduct in
theorem phi_pow_eq_one_of_sigma_pow (a : I) {n : ℕ} (hsigma : F.sigma ^ n = 1) :
    F.phi ^ n = 1 := by
  ext g
  change (F.phi ^ n) g = g
  apply CarterSplitFieldPeriodR21.fixed_generatedRoots_of_sigma_pow C pin F hsigma
    Set.univ g
  rw [generatedRoots_univ_eq_top C hBN hroot hproduct pin a]
  exact Subgroup.mem_top g

include hBN hroot hproduct in
theorem exists_whole_group_period (a : I) :
    ∃ n : ℕ, 0 < n ∧ Fintype.card k = p ^ n ∧ F.sigma ^ n = 1 ∧
      F.phi ^ n = 1 ∧ orderOf F.phi ∣ n := by
  obtain ⟨n, hn, hcard, hsigma, _⟩ :=
    CarterSplitFieldPeriodR21.exists_period_on_generatedRoots C hBN pin F a
  have hphi := phi_pow_eq_one_of_sigma_pow C hBN hroot hproduct pin F a hsigma
  exact ⟨n, hn, hcard, hsigma, hphi, orderOf_dvd_iff_pow_eq_one.mpr hphi⟩

include hBN hroot hproduct in
theorem exists_four_divisible_degree (a : I) (hfour : 4 ∣ orderOf F.phi) :
    ∃ n : ℕ, 0 < n ∧ Fintype.card k = p ^ n ∧ orderOf F.phi ∣ n ∧ 4 ∣ n := by
  obtain ⟨n, hn, hcard, _, _, horder⟩ :=
    exists_whole_group_period C hBN hroot hproduct pin F a
  exact ⟨n, hn, hcard, horder, hfour.trans horder⟩

end Feit.CarterSimpleFieldPeriodR21
