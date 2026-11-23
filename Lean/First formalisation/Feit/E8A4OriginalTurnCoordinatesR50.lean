import Feit.E8A4OriginalLatticeCoordinatesR50
import Feit.E8A4OriginalNormalizerActionR50
import Feit.TypeA4PairQuarterTurnReflectionWordR20

/-! The SAME original turn is a Weyl word after the derived lattice
normalization. Agreement on the full-rank root lattice also determines the
whole weight action, so neither a turn lift nor its signed orientation is a
source outcome premise. -/
noncomputable section
namespace Feit.E8A4OriginalTurnCoordinatesR50
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open TypeA4PairE8ReflectionsR20 TypeA4PairQuarterTurnReflectionWordR20
open E8A4OriginalLatticeCoordinatesR50 TypeA4LatticeRationalFormR20

theorem five_smul_mem_rootPair (x : WeightPair) : (5 : ℕ) • x ∈ rootPair := by
  rw [rootPair_eq_kernel]
  change pairDiscriminant ((5 : ℕ) • x) = 0
  rw [map_nsmul]
  ext <;> simp [nsmul_eq_mul, show (5 : ZMod 5) = 0 from by decide]

theorem five_smul_injective : Function.Injective (fun x : WeightPair => (5 : ℕ) • x) := by
  intro x y h
  apply Prod.ext
  · apply center_injective
    funext i
    have hi := congrArg (fun z : WeightPair => center z.1 i) h
    change center ((5 : ℕ) • x.1) i = center ((5 : ℕ) • y.1) i at hi
    rw [map_nsmul, map_nsmul] at hi
    change (5 : ℚ) * center x.1 i = 5 * center y.1 i at hi
    exact mul_left_cancel₀ (by norm_num : (5 : ℚ) ≠ 0) hi
  · apply center_injective
    funext i
    have hi := congrArg (fun z : WeightPair => center z.2 i) h
    change center ((5 : ℕ) • x.2) i = center ((5 : ℕ) • y.2) i at hi
    rw [map_nsmul, map_nsmul] at hi
    change (5 : ℚ) * center x.2 i = 5 * center y.2 i at hi
    exact mul_left_cancel₀ (by norm_num : (5 : ℚ) ≠ 0) hi

theorem weight_hom_ext (f g : WeightPair →+ WeightPair)
    (h : ∀ x : glued, f x.val = g x.val) : f = g := by
  apply AddMonoidHom.ext
  intro x
  apply five_smul_injective
  change (5 : ℕ) • f x = (5 : ℕ) • g x
  rw [← map_nsmul, ← map_nsmul]
  exact h ⟨(5 : ℕ) • x, rootPair_le_glued (five_smul_mem_rootPair x)⟩

variable {H : Type*} [Group H] {L : AddSubgroup WeightPair}
  (N : Normalization L) (action : H →* Equiv.Perm L)
  (hsimple : ∀ i : Fin 8, ∃ h : H, ∀ x : L,
    N.equivalence (action h x) = simpleReflection i (N.equivalence x))

include hsimple in
theorem original_word_representative (w : List (Fin 8)) :
    ∃ h : H, ∀ x : L, N.equivalence (action h x) = wordAction w (N.equivalence x) := by
  induction w with
  | nil => exact ⟨1, fun x => by rw [map_one]; rfl⟩
  | cons i w ih =>
    obtain ⟨hi, hhi⟩ := hsimple i
    obtain ⟨hw, hhw⟩ := ih
    refine ⟨hw * hi, fun x => ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hhw, hhi, wordAction_cons, LinearEquiv.mul_apply]

include hsimple in
/-- Simple-root representatives and the retained reflection word give the
original turn, in either glue orientation, without choosing a new turn. -/
theorem original_turn_representative : ∃ h : H, action h = N.turn.toEquiv := by
  obtain ⟨h, hh⟩ := original_word_representative N action hsimple
    TypeA4QuarterTurnWordCertificateR20.reflectionWord
  have hturn (x : L) : N.equivalence (action h x) = gluedQuarterTurn (N.equivalence x) := by
    rw [hh, wordAction_reflectionWord]
  rcases N.turn_conjugation with hn | hn
  · refine ⟨h, Equiv.ext fun x => N.equivalence.injective ((hturn x).trans (hn x).symm)⟩
  · refine ⟨h⁻¹, Equiv.ext fun x => ?_⟩
    apply N.equivalence.injective
    have hx := hturn (action h⁻¹ x)
    have hcancel : action h (action h⁻¹ x) = x := by
      rw [map_inv]
      exact (action h).apply_symm_apply x
    rw [hcancel] at hx
    have hi : N.equivalence (action h⁻¹ x) = gluedQuarterTurn.symm (N.equivalence x) := by
      rw [hx, gluedQuarterTurn.symm_apply_apply]
    exact hi.trans (hn x).symm

variable (K : Subgroup H) (S : E8A4OriginalNormalizerActionR50.Source K)
  (hrestriction : ∀ h x, (N.equivalence (action h x)).val =
    S.rootAction h (N.equivalence x).val)

include hrestriction in
/-- Equality on the actual lattice forces the same positive/inverse turn on
the whole weight space, using only additivity of its original root action. -/
theorem original_normalized_turn (w : H) (hw : action w = N.turn.toEquiv)
    (linear : WeightPair →+ WeightPair) (hlinear : ∀ x, linear x = S.rootAction w x) :
    S.rootAction w = quarterTurn.toEquiv ∨ S.rootAction w = quarterTurn.toEquiv⁻¹ := by
  rcases N.turn_conjugation with hn | hn
  · left
    have he : linear = quarterTurn.toAddMonoidHom := weight_hom_ext _ _ (by
      intro a
      obtain ⟨x, rfl⟩ := N.equivalence.surjective a
      rw [hlinear, ← hrestriction, hw]
      exact congrArg Subtype.val (hn x))
    apply Equiv.ext
    intro x
    exact (hlinear x).symm.trans (DFunLike.congr_fun he x)
  · right
    have he : linear = quarterTurn.symm.toAddMonoidHom := weight_hom_ext _ _ (by
      intro a
      obtain ⟨x, rfl⟩ := N.equivalence.surjective a
      rw [hlinear, ← hrestriction, hw]
      exact congrArg Subtype.val (hn x))
    apply Equiv.ext
    intro x
    exact (hlinear x).symm.trans (DFunLike.congr_fun he x)

set_option pp.maxSteps 20000 in
#check five_smul_mem_rootPair
set_option pp.maxSteps 20000 in
#check five_smul_injective
set_option pp.maxSteps 20000 in
#check weight_hom_ext
set_option pp.maxSteps 20000 in
#check original_word_representative
set_option pp.maxSteps 20000 in
#check original_turn_representative
set_option pp.maxSteps 20000 in
#check original_normalized_turn
end Feit.E8A4OriginalTurnCoordinatesR50
