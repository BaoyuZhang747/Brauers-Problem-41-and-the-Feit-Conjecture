import Feit.CarterGammaAlternatingMinimumR17

/-! A reduced two-letter word cannot extend beyond the actual first collision.
The collision followed by the repeated last letter shortens by two; reduced
suffixes then give the bound for every actual reduced pair-alphabet word. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaAlternatingBoundsR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaWordMinimumR17 CarterGammaSimpleReflectionPairsR17
open CarterGammaAlternatingNormalFormsR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17 InvolutionReducedPairWordsR17

private theorem not_reduced_after_collision {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1) (q r : B) (k : ℕ)
    (hc : wordElement s (CoxeterSystem.alternatingWord q r (k + 1)) =
      wordElement s (CoxeterSystem.alternatingWord r q (k + 1))) :
    ¬ IsReduced s hsq (CoxeterSystem.alternatingWord q r (k + 2)) := by
  have he : wordElement s (CoxeterSystem.alternatingWord q r (k + 2)) =
      wordElement s (CoxeterSystem.alternatingWord r q k) := by
    calc
      _ = wordElement s (CoxeterSystem.alternatingWord r q (k + 1)) *
          wordElement s [r] := by
        rw [show k + 2 = (k + 1) + 1 by omega,
          CoxeterSystem.alternatingWord_succ, List.concat_eq_append, wordElement_append]
      _ = wordElement s (CoxeterSystem.alternatingWord q r (k + 1)) *
          wordElement s [r] := by rw [← hc]
      _ = wordElement s (CoxeterSystem.alternatingWord r q k) := by
        apply Subtype.ext
        change wordProd s (CoxeterSystem.alternatingWord q r (k + 1)) *
          wordProd s [r] = wordProd s (CoxeterSystem.alternatingWord r q k)
        simp only [CoxeterSystem.alternatingWord_succ, wordProd, List.map_concat,
          List.prod_concat, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        rw [mul_assoc, hsq, mul_one]
  intro hred
  have hle := length_word_le s hsq (CoxeterSystem.alternatingWord r q k)
  rw [← he, hred, CoxeterSystem.length_alternatingWord,
    CoxeterSystem.length_alternatingWord] at hle
  omega

private theorem reduced_alternating_suffix {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1) (q r : B) (n k : ℕ)
    (hk : k ≤ n) (hred : IsReduced s hsq (CoxeterSystem.alternatingWord q r n)) :
    IsReduced s hsq (CoxeterSystem.alternatingWord q r k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    exact hred
  | succ n ih =>
    by_cases hk' : k ≤ n
    · have ht : IsReduced s hsq (CoxeterSystem.alternatingWord q r n) := by
        rw [CoxeterSystem.alternatingWord_succ'] at hred
        exact (reduced_append_parts s hsq [if Even n then r else q]
          (CoxeterSystem.alternatingWord q r n) hred).2.1
      exact ih k hk' ht
    · have hk0 : k = n + 1 := by omega
      subst k
      exact hred

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "hs" => simple_square C hBN hroot hgeo longest J rho T hT

theorem not_reduced_order_succ (q r : T) :
    ¬ IsReduced s hs (CoxeterSystem.alternatingWord q r (orderOf (s q * s r) + 1)) := by
  let m := orderOf (s q * s r)
  have hp : 0 < m := orderOf_pos (s q * s r)
  have hc : wordElement s (CoxeterSystem.alternatingWord q r m) =
      wordElement s (CoxeterSystem.alternatingWord r q m) := by
    apply Subtype.ext
    change CoxeterHeckePresentationR2.word s (CoxeterSystem.alternatingWord q r m) =
      CoxeterHeckePresentationR2.word s (CoxeterSystem.alternatingWord r q m)
    exact (word_alternating_map s q r m).trans
      ((TwoInvolutionAlternatingCollisionR17.alternating_eq_at_order
        (s q) (s r) (hs q) (hs r)).trans (word_alternating_map s r q m).symm)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change ¬ IsReduced s hs (CoxeterSystem.alternatingWord q r (m + 1))
  rw [hk] at hc ⊢
  exact not_reduced_after_collision s hs q r k hc

theorem reduced_alternating_length_le (q r : T) (n : ℕ)
    (hred : IsReduced s hs (CoxeterSystem.alternatingWord q r n)) :
    n ≤ orderOf (s q * s r) := by
  by_contra hn
  have hsub := reduced_alternating_suffix s hs q r n (orderOf (s q * s r) + 1)
    (by omega) hred
  exact not_reduced_order_succ C hBN hroot hgeo longest J rho T hT q r hsub

theorem reduced_pair_length_le (q r : T) (word : List T)
    (hmem : ∀ i ∈ word, i = q ∨ i = r) (hred : IsReduced s hs word) :
    word.length ≤ orderOf (s q * s r) := by
  rcases reduced_pair_eq_alternating s hs q r word hmem hred with he | he
  · exact reduced_alternating_length_le C hBN hroot hgeo longest J rho T hT q r
      word.length (Eq.mp (congrArg (IsReduced s hs) he) hred)
  · have h := reduced_alternating_length_le C hBN hroot hgeo longest J rho T hT r q
      word.length (Eq.mp (congrArg (IsReduced s hs) he) hred)
    simpa only [TwoInvolutionAlternatingCollisionR17.reverse_product_eq_inv
      (s q) (s r) (hs q) (hs r), orderOf_inv] using h

end Feit.CarterGammaAlternatingBoundsR17
