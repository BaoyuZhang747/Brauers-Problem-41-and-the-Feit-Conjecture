import Feit.CarterGalleryBranchesR15
import Feit.CarterRelativePositiveSignsR15
import Feit.CarterMovingRootSpanR14

/-! The actual additive relative-wall gallery crosses distinct quotient-root
images. Earlier pulled-back roots are negative at a later prefix, whereas
the next root is positive there. No Gamma-simple or adapted-gallery premise
is introduced; recognition of the Gamma reflection system is separate. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGalleryDistinctRootsR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterThetaWordInductionR14 CarterGalleryWordR15
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

section RootAction
variable {I X Y W : Type*} [Finite I] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Group W]
  (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {M : CoxeterMatrix b.support} (cs : CoxeterSystem M W)
  (e : W ≃* P.weylGroup)
  (hsimple : ∀ i : b.support, e (cs.simple i) = RootPairing.weylGroup.ofIdx P i)

include hsimple in
theorem prefix_inverts_earlier (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, cs.length (n j))
    (a : Fin k → I) (ha : ∀ j : Fin k, b.IsPos (a j))
    (hwall : ∀ j : Fin k, ¬ b.IsPos (rootAction P e (n j) (a j)))
    (i : Fin k) (j : ℕ) (hj : j ≤ k) (hij : (i : ℕ) < j) :
    ¬ b.IsPos (rootAction P e (representativeWord n j)
      (rootAction P e (representativeWord n i)⁻¹ (a i))) := by
  have hpos := (gallery_root_certificates P b cs e hsimple n k htotal a ha hwall i).1
  have hnext : ¬ b.IsPos (rootAction P e (representativeWord n (i + 1))
      (rootAction P e (representativeWord n i)⁻¹ (a i))) := by
    simpa only [representativeWord, map_mul, Equiv.Perm.mul_apply, rootAction_inv_cancel]
      using hwall i
  exact prefix_negative P b cs e hsimple n j
    (CoxeterGalleryCertificatesR14.length_prefix_eq cs n k htotal j hj)
    (i + 1) hij _ hpos hnext
end RootAction

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem relativeRoot_injective (longest : StandardLongestChoices C)
    (J : Finset I) (k : ℕ) (n : ℕ → D.W) (a : Fin k → I)
    (S : ℕ → Finset I) (hS0 : S 0 = J)
    (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C longest (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (htotal : C.coxeter.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, C.coxeter.length (n j)) :
    Function.Injective (fun j : Fin k =>
      relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j))) := by
  have hpos : ∀ j : Fin k, b.IsPos (a j) :=
    fun j => b.isPos_of_mem_support (hstep j).1
  have hwall : ∀ j : Fin k, ¬ b.IsPos (rootAction P C.rootWeyl (n j) (a j)) := by
    intro j
    change ¬ b.IsPos (C.act (n j) (a j))
    rw [(hstep j).2.2.1]
    exact CarterRelativeWallSignR15.standardWall_negative C longest (S j)
      (hsub j (Nat.le_of_lt j.isLt)) (a j) (hstep j).1 (hstep j).2.1
  have hne (i j : Fin k) (hij : i < j) :
      relativeRoot C J (C.act (representativeWord n i)⁻¹ (a i)) ≠
        relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j)) := by
    intro he
    have hn := prefix_inverts_earlier P b C.coxeter C.rootWeyl C.simple_compat
      n k htotal a hpos hwall i j (Nat.le_of_lt j.isLt) hij
    have hm := congrArg (CarterMovingRootSpanR14.quotientMap C J (representativeWord n j)) he
    rw [CarterMovingRootSpanR14.quotientMap_root,
      CarterMovingRootSpanR14.quotientMap_root] at hm
    have hc : C.act (representativeWord n j)
        (C.act (representativeWord n j)⁻¹ (a j)) = a j :=
      rootAction_inv_cancel P C.rootWeyl (representativeWord n j) (a j)
    have hprefix := CarterGalleryBranchesR15.imageSimple_prefix C J k n S hS0
      (fun l hl => (hstep ⟨l, hl⟩).2.2.2) j (Nat.le_of_lt j.isLt)
    rw [hc, hprefix] at hm
    have hnonzero := CarterAdmissibleRelativeRootR15.relativeRoot_ne_zero
      C b (S j) (a j) (hstep j).2.1
      (Finset.insert_subset (hstep j).1 (hsub j (Nat.le_of_lt j.isLt)))
    exact hn ((CarterRelativePositiveSignsR15.isPos_iff_of_relativeRoot_eq C
      (S j) (hsub j (Nat.le_of_lt j.isLt)) (a j)
      (C.act (representativeWord n j) (C.act (representativeWord n i)⁻¹ (a i)))
      hnonzero hm).mpr (hpos j))
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (hne i j hij he)
  · exact hij
  · exact False.elim (hne j i hji he.symm)

theorem exists_word_with_distinct_relative_roots (longest : StandardLongestChoices C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    ∃ (k : ℕ) (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I),
      S 0 = J ∧ S k = K ∧ representativeWord n k = w ∧
      C.coxeter.length w = ∑ j ∈ Finset.range k, C.coxeter.length (n j) ∧
      (∀ j ≤ k, S j ⊆ b.support) ∧
      (∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
        n j = standardWall C longest (S j) (a j) ∧
        S (j + 1) = C.imageSimple (n j) (S j)) ∧
      Function.Injective (fun j : Fin k =>
        relativeRoot C J (C.act (representativeWord n j)⁻¹ (a j))) := by
  obtain ⟨k, n, a, S, hS0, hSk, hp, hlen, hsub, hstep⟩ :=
    exists_word C longest J K hJ hK w himage
  refine ⟨k, n, a, S, hS0, hSk, hp, hlen, hsub, hstep, ?_⟩
  apply relativeRoot_injective C longest J k n a S hS0 hsub hstep
  rw [hp]
  exact hlen

end Feit.CarterGalleryDistinctRootsR16
