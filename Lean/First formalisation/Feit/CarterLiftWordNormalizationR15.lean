import Feit.CarterLiftWordBranchesR15

/-! The actual raw length branches supply the finite normalization induction.
Only the decreasing raw reverse value remains an explicit internal obligation;
no normalized step, gallery composition, or period is assumed. -/
noncomputable section
namespace Feit.CarterLiftWordNormalizationR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterThetaWordInductionR14 CarterThetaCoefficientReturnR14
open CarterLiftWordBranchesR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C) (hG1 : FullToReducedGeometry C)
  (hG2 : AdditiveRootProduct C)

include hBN hroot hG1 hG2 in
theorem normalized_word_value (longest : StandardLongestChoices C)
    (L J : Finset I) (hL : L ⊆ b.support) (k : ℕ)
    (n : ℕ → D.W) (a : Fin k → I) (S : ℕ → Finset I)
    (hS0 : S 0 = J) (hsub : ∀ j ≤ k, S j ⊆ b.support)
    (hstep : ∀ j : Fin k, a j ∈ b.support ∧ a j ∉ S j ∧
      n j = standardWall C longest (S j) (a j) ∧
      S (j + 1) = C.imageSimple (n j) (S j))
    (v : D.W) (hv : C.imageSimple v L = J) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi L) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo L hL rho)
    (s q : ℚ) (hs : s ≠ 0) (hq : q = s ^ 2)
    (hreverse : ∀ j : Fin k,
      C.coxeter.length (representativeWord n j * v) =
          C.coxeter.length (n j) + C.coxeter.length (n j * (representativeWord n j * v)) →
      theta (K := ℂ) (C.radical b (S (j + 1))) (C.lift (n j) : G)
          (theta (K := ℂ) (C.radical b (S j)) (C.lift (n j) : G)⁻¹
            (theta (K := ℂ) (C.radical b (S (j + 1)))
              ((C.lift (n j) * (representativeWord (fun i => C.lift (n i)) j * m) : D.N) : G)
              f.val)) =
        (((q ^ C.coxeter.length (n j) : ℚ) : ℂ))⁻¹ •
          theta (K := ℂ) (C.radical b (S (j + 1)))
            ((C.lift (n j) * (representativeWord (fun i => C.lift (n i)) j * m) : D.N) : G)
            f.val) :
    normalizedWord (K := ℂ) (fun j => C.radical b (S (j + 1)))
        (fun j => (C.lift (n j) : G)) (fun j => C.coxeter.length (n j)) s k
        (rationalTheta (K := ℂ) (C.radical b (S 0)) (m : G)
          (s ^ C.coxeter.length v) f.val) =
      rationalTheta (K := ℂ) (C.radical b (S k))
        (representativeWord (fun j => (C.lift (n j) : G)) k * (m : G))
        (s ^ C.coxeter.length (representativeWord n k * v)) f.val := by
  have hh := normalizedWord_value (K := ℂ)
    (fun j => C.radical b (S (j + 1))) (fun j => C.radical b (S j))
    (fun j => C.radical b (S j)) (fun j => (C.lift (n j) : G))
    (fun j => C.coxeter.length (n j))
    (fun j => C.coxeter.length (representativeWord n j * v))
    s q hs hq (m : G) f.val k (by
      intro j hj
      rcases raw_branch C hBN hroot hgeo hG1 hG2 longest L J hL k n a S
        hS0 hsub hstep v hv m hm rho f ⟨j, hj⟩ with ⟨hlen, hraw⟩ | ⟨hlen, hfactor⟩
      · refine Or.inl ⟨?_, ?_⟩
        · simpa only [representativeWord, mul_assoc] using hlen
        · simpa only [Subgroup.coe_mul, lift_prefix_coe] using hraw
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · simpa only [representativeWord, mul_assoc] using hlen
        · simpa only [Subgroup.coe_mul, lift_prefix_coe] using hfactor
        · simpa only [Subgroup.coe_mul, lift_prefix_coe] using hreverse ⟨j, hj⟩ hlen)
  simpa only [representativeWord, one_mul] using hh

end Feit.CarterLiftWordNormalizationR15
