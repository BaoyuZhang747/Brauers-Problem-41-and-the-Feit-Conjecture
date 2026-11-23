import Feit.FiniteSourceTwoColourTorusR6
import Feit.FiniteSourceUniformStabilizerR6

/-! Literal scalar translation of the constructed unequal two-colour
labels. The distinct first colour detects the original small coset; the
large coset follows by subgroup inclusion. No stabilizer identity is input. -/

noncomputable section
namespace Feit.FiniteSourceTwoColourTranslateR6
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open ScalarCosetStabilizerR3 StaircaseYoungDiagramsR2
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3 SourceScalarLabelActionR5

variable {L : Type*} [Field L]

theorem scalarColour_eq_first_iff (k : ℕ) (lam : Lˣ) (a b : ℕ)
    (ha : 0 < a) (hab : a ≠ b) (x : Lˣ) :
    scalarColour k lam a b x = staircase a ↔ x ∈ coset k lam := by
  classical
  by_cases hx : x ∈ coset k lam
  · simp [scalarColour, hx]
  · by_cases hy : x ∈ coset (2 * k) lam <;>
      simp [scalarColour, hx, hy, Ne.symm (staircase_ne_of_ne hab),
        Ne.symm (OrdinaryUniformTorusLabelR6.staircase_ne_bot ha)]

theorem large_coset_eq_of_small (k : ℕ) (lam mu : Lˣ)
    (h : coset k lam = coset k mu) : coset (2 * k) lam = coset (2 * k) mu :=
  (support_eq_iff _ _ _).mpr
    (rootsOfUnity_le_of_dvd (dvd_mul_left k 2) ((support_eq_iff _ _ _).mp h))

theorem scalarColour_eq_of_small (k : ℕ) (lam mu : Lˣ) (a b : ℕ)
    (h : coset k lam = coset k mu) (x : Lˣ) :
    scalarColour k lam a b x = scalarColour k mu a b x := by
  unfold scalarColour
  rw [h, large_coset_eq_of_small k lam mu h]

theorem scalarColour_translate (k : ℕ) (lam c : Lˣ) (a b : ℕ) (x : Lˣ) :
    scalarColour k (c * lam) a b (c * x) = scalarColour k lam a b x := by
  have hm (j : ℕ) : c * x ∈ coset j (c * lam) ↔ x ∈ coset j lam := by
    change (c * lam)⁻¹ * (c * x) ∈ rootsOfUnity j L ↔ lam⁻¹ * x ∈ rootsOfUnity j L
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  unfold scalarColour
  by_cases hx : x ∈ coset k lam
  · rw [if_pos ((hm k).mpr hx), if_pos hx]
  · rw [if_neg (mt (hm k).mp hx), if_neg hx]
    by_cases hy : x ∈ coset (2 * k) lam
    · rw [if_pos ((hm (2 * k)).mpr hy), if_pos hy]
    · rw [if_neg (mt (hm (2 * k)).mp hy), if_neg hy]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)
  (lam mu : Lˣ) (hlam : Stable φ k lam) (hmu : Stable φ k mu)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

include hab in
theorem labels_scalar_eq_iff (c : fixedTorus φ 1) :
    scalarLabelAction F L p ψ φ Q hφ hQ (rank k a b).factorial
      (Nat.factorial_pos _) (rank k a b) c
      (labels φ k lam hlam F p ψ h2kp a b ha hb) =
        labels φ k mu hmu F p ψ h2kp a b ha hb ↔
      coset k (c.val * lam) = coset k mu := by
  classical
  let ell := labels φ k lam hlam F p ψ h2kp a b ha hb
  let ell' := labels φ k mu hmu F p ψ h2kp a b ha hb
  let e := boundedScalarPermutation F L p ψ φ Q hφ hQ (rank k a b).factorial
    (Nat.factorial_pos _) (rank k a b) c
  let inc := DivisorTorusPairingR4.inclusion φ 1 (rank k a b).factorial (one_dvd _)
  constructor
  · intro heq
    let x : coset (2 * k) lam := ⟨lam, self_mem_support _ _⟩
    let s := supportPoint φ k lam hlam F p ψ h2kp a b ha hb x
    let o := pointOrbit _ (rank k a b) s
    have h0 : ell.val o = staircase a := by
      rw [labels_apply φ k lam hlam F p ψ h2kp a b ha hb o s.val rfl]
      change scalarColour k lam a b lam = _
      exact (scalarColour_eq_first_iff k lam a b ha hab lam).mpr (self_mem_support _ _)
    have he := scalarLabelAction_apply F L p ψ φ Q hφ hQ (rank k a b).factorial
      (Nat.factorial_pos _) (rank k a b) c ell o
    change (scalarLabelAction F L p ψ φ Q hφ hQ (rank k a b).factorial
      (Nat.factorial_pos _) (rank k a b) c ell).val (e o) = ell.val o at he
    rw [heq, h0] at he
    have hv := labels_apply φ k mu hmu F p ψ h2kp a b ha hb (e o) (inc c * s.val) rfl
    change ell'.val (e o) = _ at hv
    rw [hv] at he
    change scalarColour k mu a b (c.val * lam) = staircase a at he
    have hm := (scalarColour_eq_first_iff k mu a b ha hab (c.val * lam)).mp he
    exact ((support_eq_iff _ _ _).mpr hm).symm
  · intro hc
    apply Subtype.ext
    funext o
    obtain ⟨o, rfl⟩ := e.surjective o
    rw [scalarLabelAction_apply]
    obtain ⟨x, hx⟩ := Quotient.exists_rep o.val
    have hx' : Quotient.mk _ (inc c * x) = (e o).val := by
      change scalarOrbitAction F L p ψ φ Q hφ hQ (rank k a b).factorial
        (Nat.factorial_pos _) c (Quotient.mk _ x) =
          scalarOrbitAction F L p ψ φ Q hφ hQ (rank k a b).factorial
            (Nat.factorial_pos _) c o.val
      exact congrArg _ hx
    rw [labels_apply φ k lam hlam F p ψ h2kp a b ha hb o x hx,
      labels_apply φ k mu hmu F p ψ h2kp a b ha hb (e o) (inc c * x) hx']
    change scalarColour k lam a b x.val = scalarColour k mu a b (c.val * x.val)
    rw [← scalarColour_eq_of_small k (c.val * lam) mu a b hc,
      scalarColour_translate]

omit mu hmu in
include hab in
theorem labels_scalar_fixed_iff (c : fixedTorus φ 1) :
    scalarLabelAction F L p ψ φ Q hφ hQ (rank k a b).factorial
      (Nat.factorial_pos _) (rank k a b) c
      (labels φ k lam hlam F p ψ h2kp a b ha hb) =
        labels φ k lam hlam F p ψ h2kp a b ha hb ↔ c.val ^ k = 1 := by
  rw [labels_scalar_eq_iff F p ψ φ Q hφ hQ k h2kp lam lam hlam hlam a b ha hb hab c]
  exact scalar_stabilizer_iff (rootsOfUnity k L) lam c.val

end Feit.FiniteSourceTwoColourTranslateR6
