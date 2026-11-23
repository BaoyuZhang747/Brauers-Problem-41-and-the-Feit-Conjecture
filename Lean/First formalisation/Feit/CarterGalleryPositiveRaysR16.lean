import Feit.CarterGalleryDistinctRootsR16

/-! Positive rational rays of the actual gallery roots are distinct.
The proof uses original simple-root coefficients and opposite signs at
a later prefix. It does not construct the normalized Gamma root system. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGalleryPositiveRaysR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterThetaWordInductionR14 CarterGalleryWordR15
open RootCoxeterLengthR14 CarterGalleryDistinctRootsR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem isPos_iff_of_relativeRoot_pos_smul (J : Finset I) (hJ : J ⊆ b.support)
    (a c : I) (s : ℚ) (hs : 0 < s) (ha : relativeRoot C J a ≠ 0)
    (he : relativeRoot C J c = s • relativeRoot C J a) : b.IsPos c ↔ b.IsPos a := by
  have hout : P.root a ∉ C.rootSpan J := by
    intro hm
    exact ha ((Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr hm)
  have hrel : P.root c - s • P.root a ∈ C.rootSpan J := by
    apply (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp
    change (C.rootSpan J).mkQ (P.root c - s • P.root a) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr he
  exact RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b J hJ a c s hs hout hrel

variable (longest : StandardLongestChoices C)
  (J : Finset I) (k : ℕ) (n : ℕ → D.W) (a : Fin k → I)
  (S : ℕ → Finset I) (hS0 : S 0 = J)
  (hsub : ∀ j ≤ k, S j ⊆ b.support)
  (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
    n j = standardWall C longest (S j) (a j) ∧
    S (j + 1) = C.imageSimple (n j) (S j))
  (htotal : C.coxeter.length (representativeWord n k) =
    ∑ j ∈ Finset.range k, C.coxeter.length (n j))

include hS0 hsub hstep htotal in
theorem earlier_relativeRoot_ne_pos_smul (i j : Fin k) (hij : i < j)
    (s : ℚ) (hs : 0 < s) :
    relativeRoot C J (C.act (representativeWord n i)⁻¹ (a i)) ≠
      s • relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j)) := by
  have hpos : ∀ l : Fin k, b.IsPos (a l) :=
    fun l => b.isPos_of_mem_support (hstep l).1
  have hwall : ∀ l : Fin k, ¬ b.IsPos (rootAction P C.rootWeyl (n l) (a l)) := by
    intro l
    change ¬ b.IsPos (C.act (n l) (a l))
    rw [(hstep l).2.2.1]
    exact CarterRelativeWallSignR15.standardWall_negative C longest (S l)
      (hsub l (Nat.le_of_lt l.isLt)) (a l) (hstep l).1 (hstep l).2.1
  intro he
  have hn := prefix_inverts_earlier P b C.coxeter C.rootWeyl C.simple_compat
    n k htotal a hpos hwall i j (Nat.le_of_lt j.isLt) hij
  have hm := congrArg (CarterMovingRootSpanR14.quotientMap C J (representativeWord n j)) he
  rw [map_smul, CarterMovingRootSpanR14.quotientMap_root,
    CarterMovingRootSpanR14.quotientMap_root] at hm
  have hc : C.act (representativeWord n j)
      (C.act (representativeWord n j)⁻¹ (a j)) = a j :=
    CarterGalleryRootCertificatesR14.rootAction_inv_cancel P C.rootWeyl (representativeWord n j) (a j)
  have hprefix := CarterGalleryBranchesR15.imageSimple_prefix C J k n S hS0
    (fun l hl => (hstep ⟨l, hl⟩).2.2.2) j (Nat.le_of_lt j.isLt)
  rw [hc, hprefix] at hm
  have hnonzero := CarterAdmissibleRelativeRootR15.relativeRoot_ne_zero
    C b (S j) (a j) (hstep j).2.1
    (Finset.insert_subset (hstep j).1 (hsub j (Nat.le_of_lt j.isLt)))
  exact hn ((isPos_iff_of_relativeRoot_pos_smul C
    (S j) (hsub j (Nat.le_of_lt j.isLt)) (a j)
    (C.act (representativeWord n j) (C.act (representativeWord n i)⁻¹ (a i)))
    s hs hnonzero hm).mpr (hpos j))

include hS0 hsub hstep htotal in
theorem eq_of_relativeRoot_pos_smul (i j : Fin k) (s : ℚ) (hs : 0 < s)
    (he : relativeRoot C J (C.act (representativeWord n i)⁻¹ (a i)) =
      s • relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j))) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (earlier_relativeRoot_ne_pos_smul C longest J k n a S
      hS0 hsub hstep htotal i j hij s hs he)
  · exact hij
  · have hrev : relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j)) =
        s⁻¹ • relativeRoot C J (C.act (representativeWord n i)⁻¹ (a i)) := by
      rw [he, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
    exact False.elim (earlier_relativeRoot_ne_pos_smul C longest J k n a S
      hS0 hsub hstep htotal j i hji s⁻¹ (inv_pos.mpr hs) hrev)

theorem exists_word_with_distinct_positive_rays
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    ∃ (k : ℕ) (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I),
      S 0 = J ∧ S k = K ∧ representativeWord n k = w ∧
      C.coxeter.length w = ∑ j ∈ Finset.range k, C.coxeter.length (n j) ∧
      (∀ j ≤ k, S j ⊆ b.support) ∧
      (∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
        n j = standardWall C longest (S j) (a j) ∧
        S (j + 1) = C.imageSimple (n j) (S j)) ∧
      (∀ (i j : Fin k) (s : ℚ), 0 < s →
        relativeRoot C J (C.act (representativeWord n i)⁻¹ (a i)) =
          s • relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j)) → i = j) := by
  obtain ⟨k, n, a, S, hS0, hSk, hp, hlen, hsub, hstep⟩ :=
    exists_word C longest J K hJ hK w himage
  refine ⟨k, n, a, S, hS0, hSk, hp, hlen, hsub, hstep, ?_⟩
  intro i j s hs he
  apply eq_of_relativeRoot_pos_smul C longest J k n a S hS0 hsub hstep _ i j s hs he
  rw [hp]
  exact hlen

end Feit.CarterGalleryPositiveRaysR16
