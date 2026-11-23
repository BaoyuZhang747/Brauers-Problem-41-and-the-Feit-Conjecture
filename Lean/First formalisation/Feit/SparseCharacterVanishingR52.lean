import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The sparse-character consequence of finite Fourier uncertainty used in
the two odd-D staircase arguments.  Coefficient recovery and the triangle
inequality suffice; no Fourier transform or geometric support is assumed. -/

noncomputable section
open scoped Classical BigOperators ComplexConjugate

namespace Feit.SparseCharacterVanishingR52

variable {T I : Type*} [Fintype T] [Fintype I]

def characterSum (a : I → ℂ) (v : I → T → ℂ) (x : T) : ℂ :=
  ∑ i, a i * v i x

theorem coefficient_recovery (a : I → ℂ) (v : I → T → ℂ)
    (horth : ∀ i j, ∑ x, conj (v i x) * v j x =
      if i = j then (Fintype.card T : ℂ) else 0) (i : I) :
    ∑ x, conj (v i x) * characterSum a v x =
      (Fintype.card T : ℂ) * a i := by
  classical
  calc
    ∑ x, conj (v i x) * characterSum a v x =
        ∑ x, ∑ j, a j * (conj (v i x) * v j x) := by
      simp only [characterSum, Finset.mul_sum]
      congr 1
      funext x
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, a j * ∑ x, conj (v i x) * v j x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (Fintype.card T : ℂ) * a i := by
      simp only [horth]
      simp [mul_comm]

theorem sparse_zero_of_orthogonal (a : I → ℂ) (v : I → T → ℂ)
    (hunit : ∀ i x, ‖v i x‖ = 1)
    (horth : ∀ i j, ∑ x, conj (v i x) * v j x =
      if i = j then (Fintype.card T : ℂ) else 0)
    (B : Finset T) (hvanish : ∀ x, x ∉ B → characterSum a v x = 0)
    (hsmall : B.card * Fintype.card I < Fintype.card T) :
    ∀ x, characterSum a v x = 0 := by
  classical
  let A : ℝ := ∑ i, ‖a i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hpoint (x : T) : ‖characterSum a v x‖ ≤ A := by
    simpa only [characterSum, norm_mul, hunit, mul_one] using
      (norm_sum_le Finset.univ (fun i => a i * v i x))
  have hrecover (i : I) :
      (Fintype.card T : ℂ) * a i = ∑ x ∈ B, conj (v i x) * characterSum a v x := by
    rw [← coefficient_recovery a v horth i]
    symm
    apply Finset.sum_subset (Finset.subset_univ B)
    intro x _ hx
    rw [hvanish x hx, mul_zero]
  have hcoeff (i : I) :
      (Fintype.card T : ℝ) * ‖a i‖ ≤ (B.card : ℝ) * A := by
    calc
      (Fintype.card T : ℝ) * ‖a i‖ = ‖(Fintype.card T : ℂ) * a i‖ := by
        simp [norm_mul]
      _ = ‖∑ x ∈ B, conj (v i x) * characterSum a v x‖ :=
        congrArg norm (hrecover i)
      _ ≤ ∑ x ∈ B, ‖conj (v i x) * characterSum a v x‖ := norm_sum_le _ _
      _ = ∑ x ∈ B, ‖characterSum a v x‖ := by simp [norm_mul, hunit]
      _ ≤ ∑ _x ∈ B, A := Finset.sum_le_sum fun x _ => hpoint x
      _ = (B.card : ℝ) * A := by simp
  have hsum : (Fintype.card T : ℝ) * A ≤
      (Fintype.card I : ℝ) * ((B.card : ℝ) * A) := by
    simpa [A, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoeff i))
  have hsmallR : (B.card : ℝ) * (Fintype.card I : ℝ) < (Fintype.card T : ℝ) := by
    exact_mod_cast hsmall
  have hA0 : A = 0 := by
    by_contra hn
    have hp : 0 < A := lt_of_le_of_ne hA (Ne.symm hn)
    have := mul_pos (sub_pos.mpr hsmallR) hp
    nlinarith
  intro x
  apply norm_eq_zero.mp
  exact le_antisymm (hA0 ▸ hpoint x) (norm_nonneg _)

theorem sparse_character_zero [AddCommGroup T]
    (a : I → ℂ) (chi : I → AddChar T ℂ) (hinj : Function.Injective chi)
    (B : Finset T)
    (hvanish : ∀ x, x ∉ B → characterSum a (fun i x => chi i x) x = 0)
    (hsmall : B.card * Fintype.card I < Fintype.card T) :
    ∀ x, characterSum a (fun i x => chi i x) x = 0 := by
  classical
  apply sparse_zero_of_orthogonal a (fun i x => chi i x)
    (fun i x => (chi i).norm_apply x) ?_ B hvanish hsmall
  intro i j
  have hz : (chi i)⁻¹ * chi j = (0 : AddChar T ℂ) ↔ i = j := by
    change (chi i)⁻¹ * chi j = 1 ↔ i = j
    rw [inv_mul_eq_one]
    exact hinj.eq_iff
  have h := AddChar.sum_eq_ite ((chi i)⁻¹ * chi j)
  simpa only [AddChar.mul_apply, AddChar.inv_apply,
    AddChar.map_neg_eq_conj, hz] using h


end Feit.SparseCharacterVanishingR52
