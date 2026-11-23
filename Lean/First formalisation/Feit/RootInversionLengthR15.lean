import Feit.CarterGalleryRootCertificatesR14

/-! Whole-product length from the signs of actual inversion roots.
The proof repeatedly chooses a genuine Coxeter descent. It supplies an
internal bridge from proved root geometry, not a gallery or period input. -/
noncomputable section
namespace Feit.RootInversionLengthR15
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

variable {I X Y W : Type*} [Finite I] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Group W]
  (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {M : CoxeterMatrix b.support} (cs : CoxeterSystem M W)
  (e : W ≃* P.weylGroup)
  (hsimple : ∀ i : b.support, e (cs.simple i) = RootPairing.weylGroup.ofIdx P i)

include hsimple in
theorem negative_inverse_iff_left_descent (w : W) (i : b.support) :
    ¬ b.IsPos (rootAction P e w⁻¹ i) ↔ cs.IsLeftDescent w i := by
  rw [← cs.isRightDescent_inv_iff]
  change ¬ b.IsPos (rootAction P e w⁻¹ i) ↔
    cs.length (w⁻¹ * cs.simple i) < cs.length w⁻¹
  rw [← rootReflection_simple P b cs e hsimple i]
  exact negative_iff_length_mul_reflection_lt P b cs e hsimple w⁻¹ i
    (b.isPos_of_mem_support i.property)

include hsimple in
theorem length_mul_add_eq_of_inversions_negative (t w : W)
    (hinv : ∀ a : I, b.IsPos a → ¬ b.IsPos (rootAction P e t a) →
      ¬ b.IsPos (rootAction P e w⁻¹ a)) :
    cs.length (t * w) + cs.length t = cs.length w := by
  have haux : ∀ k : ℕ, ∀ t : W, cs.length t = k → ∀ w : W,
      (∀ a : I, b.IsPos a → ¬ b.IsPos (rootAction P e t a) →
        ¬ b.IsPos (rootAction P e w⁻¹ a)) →
      cs.length (t * w) + cs.length t = cs.length w := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t hk w hinv
      by_cases ht : t = 1
      · subst t
        simp
      obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one ht
      let v : W := cs.simple i * t
      have hvlen : cs.length v + 1 = cs.length t := cs.isLeftDescent_iff.mp hi
      have htv : cs.simple i * v = t := cs.simple_mul_simple_cancel_left i
      have hlt : cs.length v < k := by omega
      have hadd : cs.length (cs.simple i * v) = cs.length (cs.simple i) + cs.length v := by
        rw [htv, cs.length_simple]
        omega
      have hvinv : ∀ a : I, b.IsPos a → ¬ b.IsPos (rootAction P e v a) →
          ¬ b.IsPos (rootAction P e w⁻¹ a) := by
        intro a ha hneg
        have hn := negative_of_additive P b cs e hsimple (cs.simple i) v hadd a ha hneg
        rw [htv] at hn
        exact hinv a ha hn
      have hv := ih (cs.length v) hlt v rfl w hvinv
      have hiNeg : ¬ b.IsPos (rootAction P e (cs.simple i) i) := by
        rw [rootAction_simple P b cs e hsimple]
        exact fun h => ((reflected_self_pos_iff P b i).mp h)
          (b.isPos_of_mem_support i.property)
      let beta : I := rootAction P e v⁻¹ i
      have hbeta : b.IsPos beta := inverse_wall_root_pos P b cs e hsimple
        (cs.simple i) v i (b.isPos_of_mem_support i.property) hadd hiNeg
      have htBeta : ¬ b.IsPos (rootAction P e t beta) := by
        rw [← htv, map_mul, Equiv.Perm.mul_apply]
        change ¬ b.IsPos (rootAction P e (cs.simple i)
          (rootAction P e v (rootAction P e v⁻¹ i)))
        rw [rootAction_inv_cancel]
        exact hiNeg
      have hneg : ¬ b.IsPos (rootAction P e (v * w)⁻¹ i) := by
        simpa only [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, beta]
          using hinv beta hbeta htBeta
      have hstep := cs.isLeftDescent_iff.mp
        ((negative_inverse_iff_left_descent P b cs e hsimple (v * w) i).mp hneg)
      rw [← mul_assoc, htv] at hstep
      omega
  exact haux (cs.length t) t rfl w hinv

include hsimple in
theorem length_mul_eq_add_of_inversions_positive (t w : W)
    (hinv : ∀ a : I, b.IsPos a → ¬ b.IsPos (rootAction P e t a) →
      b.IsPos (rootAction P e w⁻¹ a)) :
    cs.length (t * w) = cs.length t + cs.length w := by
  have hnegative : ∀ a : I, b.IsPos a → ¬ b.IsPos (rootAction P e t⁻¹ a) →
      ¬ b.IsPos (rootAction P e (t * w)⁻¹ a) := by
    intro a ha hn
    let beta : I := rootAction P e t⁻¹ a
    have hp : b.IsPos (P.reflectionPerm beta beta) :=
      (reflected_self_pos_iff P b beta).mpr hn
    have ht : ¬ b.IsPos (rootAction P e t (P.reflectionPerm beta beta)) := by
      rw [rootAction_reflected_self]
      have hc : rootAction P e t beta = a := rootAction_inv_cancel P e t a
      rw [hc]
      exact fun h => ((reflected_self_pos_iff P b a).mp h) ha
    have hpos := hinv _ hp ht
    rw [rootAction_reflected_self] at hpos
    have hnot := (reflected_self_pos_iff P b (rootAction P e w⁻¹ beta)).mp hpos
    simpa only [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, beta] using hnot
  have h := length_mul_add_eq_of_inversions_negative P b cs e hsimple t⁻¹ (t * w) hnegative
  simp only [inv_mul_cancel_left, cs.length_inv] at h
  omega

end Feit.RootInversionLengthR15
