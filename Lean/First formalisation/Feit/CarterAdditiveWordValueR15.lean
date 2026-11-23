import Feit.CarterLiftWordNormalizationR15
import Feit.CarterOriginalAveragesR15

/-! A constructed additive word equals its single literal Carter average on
the original induced carrier. This uses only additive raw composition and
actual radical invariance, so it applies before any Gamma hypothesis. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterAdditiveWordValueR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open CarterGalleryBranchesR15 CarterLiftWordBranchesR15
open CarterLiftCompositionR15 RadicalAverageTranslationR14
open RadicalAverageProductCompositionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem theta_one (hgeo : StandardLeviSplits C) (J : Finset I)
    (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b J) 1 f.val = f.val := by
  have ht : translate (K := ℂ) 1 f.val = f.val := by
    funext x
    simp only [translate_apply, inv_one, one_mul]
  change average (K := ℂ) (C.radical b J) (translate (K := ℂ) 1 f.val) = f.val
  rw [ht]
  exact RadicalThetaReductionR14.average_fixed (K := ℂ) (C.radical b J) f.val
    (CarterOriginalAveragesR15.original_coind_left_invariant C hgeo J hJ rho f)
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem additive_word_value {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (S : ℕ → Finset I) (hS0 : S 0 = J)
    (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j < k, S (j + 1) = C.imageSimple (n j) (S j))
    (htotal : C.coxeter.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, C.coxeter.length (n j)) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) (z : ℚ) (hz : z ≠ 0) :
    normalizedWord (K := ℂ) (fun j => C.radical b (S (j + 1)))
        (fun j => (C.lift (n j) : G)) (fun j => C.coxeter.length (n j)) z k f.val =
      rationalTheta (K := ℂ) (C.radical b (S k))
        (representativeWord (fun j => (C.lift (n j) : G)) k)
        (z ^ C.coxeter.length (representativeWord n k)) f.val := by
  have hh := normalizedWord_value (K := ℂ)
    (fun j => C.radical b (S (j + 1))) (fun j => C.radical b (S j))
    (fun j => C.radical b (S j)) (fun j => (C.lift (n j) : G))
    (fun j => C.coxeter.length (n j))
    (fun j => C.coxeter.length (representativeWord n j))
    z (z ^ 2) hz rfl (1 : G) f.val k (by
      intro j hj
      have hlen := CoxeterGalleryCertificatesR14.length_step_eq C.coxeter n k htotal j hj
      refine Or.inl ⟨hlen, ?_⟩
      have hraw := full_comp_lifts C hBN hroot hgeo hG1 hG2
        J (S j) (S (j + 1)) hJ (hsub j (Nat.le_of_lt hj)) (hsub (j + 1) hj)
        (n j) (representativeWord n j)
        (imageSimple_prefix C J k n S hS0 hstep j (Nat.le_of_lt hj))
        (hstep j hj).symm hlen (C.lift (n j))
        (representativeWord (fun i => C.lift (n i)) j)
        (C.lift_quotient (n j)) (lift_prefix_quotient C n j) rho f
      simpa only [mul_one, Subgroup.coe_mul, lift_prefix_coe] using hraw)
  have hzero : rationalTheta (K := ℂ) (C.radical b (S 0)) 1
      (z ^ C.coxeter.length (representativeWord n 0)) f.val = f.val := by
    simp only [representativeWord, C.coxeter.length_one, pow_zero, hS0,
      rationalTheta, Rat.cast_one, one_smul, theta_one C hgeo J hJ rho f]
  rw [hzero] at hh
  simpa only [mul_one] using hh

end Feit.CarterAdditiveWordValueR15
