import Feit.HeckePositiveParameterUniquenessR16
import Mathlib.Algebra.Ring.Action.ConjAct

/-! Positive quadratic parameters remove the scalar in a projective alternating
word relation. The alternating words use Mathlib's convention of ending in the
second index. The geometric projective relation is an explicit intermediate;
no relative Coxeter presentation or ambient length additivity is inferred. -/
noncomputable section
namespace Feit.HeckeProjectiveBraidR17

open CoxeterHeckePresentationR2

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

theorem isUnit_of_quadratic (a : A) (q : K) (hq : q ≠ 0)
    (h : a * a = (q - 1) • a + q • (1 : A)) : IsUnit a := by
  have he : a * a - (q - 1) • a = q • (1 : A) := by rw [h]; abel
  refine ⟨⟨a, q⁻¹ • (a - (q - 1) • (1 : A)), ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, he,
      smul_smul, inv_mul_cancel₀ hq, one_smul]
  · rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, he,
      smul_smul, inv_mul_cancel₀ hq, one_smul]

theorem units_word_val (t : I → Aˣ) (w : List I) :
    ((word t w : Aˣ) : A) = word (fun i => (t i : A)) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word_cons, word_cons, Units.val_mul, ih]

theorem alternating_shift {M : Type*} [Monoid M] (t : I → M)
    (i j : I) (m : ℕ) :
    word t (CoxeterSystem.alternatingWord j i m) * t j =
      (if Even m then t j else t i) *
        word t (CoxeterSystem.alternatingWord i j m) := by
  calc
    _ = word t ((CoxeterSystem.alternatingWord j i m).concat j) := by
      simp only [word, List.map_concat, List.prod_concat]
    _ = word t (CoxeterSystem.alternatingWord i j (m + 1)) := rfl
    _ = _ := by
      rw [CoxeterSystem.alternatingWord_succ', word_cons]
      split_ifs <;> rfl

variable [CharZero K]

theorem alternating_eq_of_scalar (t : I → A) (q : I → ℚ)
    (hq : ∀ i, 1 < q i)
    (hquad : ∀ i, t i * t i = ((q i : K) - 1) • t i + (q i : K) • (1 : A))
    (hind : ∀ i, LinearIndependent K ![t i, (1 : A)])
    (i j : I) (m : ℕ) (c : K)
    (hline : word t (CoxeterSystem.alternatingWord i j m) =
      c • word t (CoxeterSystem.alternatingWord j i m)) :
    c = 1 ∧ word t (CoxeterSystem.alternatingWord i j m) =
      word t (CoxeterSystem.alternatingWord j i m) ∧
      (¬Even m → q i = q j) := by
  let tu : I → Aˣ := fun k => (isUnit_of_quadratic (t k) (q k : K)
    (Rat.cast_ne_zero.mpr (lt_trans zero_lt_one (hq k)).ne') (hquad k)).unit
  have htu (k : I) : (tu k : A) = t k := IsUnit.unit_spec _
  let u : Aˣ := word tu (CoxeterSystem.alternatingWord i j m)
  have hu : (u : A) = word t (CoxeterSystem.alternatingWord i j m) := by
    exact (units_word_val tu _).trans (by simp only [htu])
  let f : A →ₐ[K] A := MulSemiringAction.toAlgHom K A (ConjAct.toConjAct u)
  have hm : (u : A) * t j =
      c • ((if Even m then t j else t i) * (u : A)) := by
    rw [hu]
    calc
      _ = (c • word t (CoxeterSystem.alternatingWord j i m)) * t j :=
        congrArg (fun x : A => x * t j) hline
      _ = _ := by rw [smul_mul_assoc, alternating_shift]
  have hf : f (t j) = c • (if Even m then t j else t i) := by
    change (u : A) * t j * ↑(u⁻¹) = _
    rw [hm, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hqf := congrArg f (hquad j)
  simp only [map_mul, map_add, map_smul, map_one, hf] at hqf
  by_cases he : Even m
  · simp only [if_pos he] at hqf
    obtain ⟨hc, _⟩ := HeckePositiveParameterUniquenessR16.scalar_and_parameter
      (t j) (hind j) (q j) (q j) (hq j) (hq j) c (hquad j) hqf
    exact ⟨hc, by simpa only [hc, one_smul] using hline,
      fun hn => False.elim (hn he)⟩
  · simp only [if_neg he] at hqf
    obtain ⟨hc, hqij⟩ := HeckePositiveParameterUniquenessR16.scalar_and_parameter
      (t i) (hind i) (q j) (q i) (hq j) (hq i) c (hquad i) hqf
    exact ⟨hc, by simpa only [hc, one_smul] using hline, fun _ => hqij.symm⟩

end Feit.HeckeProjectiveBraidR17
