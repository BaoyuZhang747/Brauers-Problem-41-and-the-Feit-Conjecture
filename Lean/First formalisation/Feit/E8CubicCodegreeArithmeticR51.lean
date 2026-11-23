import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The original cubic codegree calculation from the published raw factor
degrees and Jordan degree equation. All quantities refer to the same character;
the codegree itself is a deduction, never a background input. -/
set_option Elab.async false
namespace Feit.E8CubicCodegreeArithmeticR51

def phi1 (q : ℚ) := q - 1
def phi2 (q : ℚ) := q + 1
def phi3 (q : ℚ) := q ^ 2 + q + 1
def phi4 (q : ℚ) := q ^ 2 + 1
def phi6 (q : ℚ) := q ^ 2 - q + 1
def phi8 (q : ℚ) := q ^ 4 + 1
def phi10 (q : ℚ) := q ^ 4 - q ^ 3 + q ^ 2 - q + 1
def phi12 (q : ℚ) := q ^ 4 - q ^ 2 + 1
def phi18 (q : ℚ) := q ^ 6 - q ^ 3 + 1

def e6PrimePart (q : ℚ) :=
  (q ^ 2 - 1) * (q ^ 5 + 1) * (q ^ 6 - 1) *
    (q ^ 8 - 1) * (q ^ 9 + 1) * (q ^ 12 - 1)
def a2PrimePart (q : ℚ) := (q ^ 2 - 1) * (q ^ 3 + 1)
def centralizerPrimePart (q : ℚ) := e6PrimePart q * a2PrimePart q
def e6DegreeNumerator (q : ℚ) :=
  q ^ 7 * phi1 q ^ 4 * phi2 q ^ 6 * phi4 q ^ 2 * phi8 q * phi10 q
def unipotentDegreeNumerator (q : ℚ) :=
  q ^ 8 * phi1 q ^ 5 * phi2 q ^ 6 * phi4 q ^ 2 * phi8 q * phi10 q
def codegree (q : ℚ) :=
  3 * q ^ 112 * phi2 q ^ 2 * phi3 q ^ 2 * phi6 q ^ 4 * phi12 q * phi18 q

theorem a2_partition_specialization (q : ℚ) (hq : 1 < q) :
    ((q + 1) * (q ^ 2 - 1) * (q ^ 3 + 1) * q * (q ^ 2 - 1)) /
      ((q + 1) ^ 2 * (q ^ 2 - 1) * (q ^ 3 + 1)) = q * phi1 q := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hp : q + 1 ≠ 0 := ne_of_gt (by positivity)
  have hm : q - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have h2 : q ^ 2 - 1 ≠ 0 := by
    rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by ring]
    exact mul_ne_zero hm hp
  have h3 : q ^ 3 + 1 ≠ 0 := ne_of_gt (by positivity)
  unfold phi1
  field_simp
  <;> ring

theorem e6_prime_factorization (q : ℚ) :
    e6PrimePart q = phi1 q ^ 4 * phi2 q ^ 6 * phi3 q ^ 2 * phi4 q ^ 2 *
      phi6 q ^ 3 * phi8 q * phi10 q * phi12 q * phi18 q := by
  unfold e6PrimePart phi1 phi2 phi3 phi4 phi6 phi8 phi10 phi12 phi18
  ring

theorem a2_prime_factorization (q : ℚ) :
    a2PrimePart q = phi1 q * phi2 q ^ 2 * phi6 q := by
  unfold a2PrimePart phi1 phi2 phi6
  ring

private theorem factor_monomial (q a b c d e f g h i : ℚ) :
    (3 * q ^ 112 * b ^ 2 * c ^ 2 * e ^ 4 * h * i) *
      (q ^ 8 * a ^ 5 * b ^ 6 * d ^ 2 * f * g) =
    3 * q ^ 120 *
      ((a ^ 4 * b ^ 6 * c ^ 2 * d ^ 2 * e ^ 3 * f * g * h * i) *
        (a * b ^ 2 * e)) := by
  ring

theorem numerator_cancellation (q : ℚ) :
    codegree q * unipotentDegreeNumerator q = 3 * q ^ 120 * centralizerPrimePart q := by
  unfold centralizerPrimePart
  rw [e6_prime_factorization, a2_prime_factorization]
  exact factor_monomial q (phi1 q) (phi2 q) (phi3 q) (phi4 q) (phi6 q)
    (phi8 q) (phi10 q) (phi12 q) (phi18 q)

theorem product_unipotent_degree (q d6 d2 : ℚ)
    (h6 : 3 * d6 = e6DegreeNumerator q) (h2 : d2 = q * phi1 q) :
    3 * (d6 * d2) = unipotentDegreeNumerator q := by
  calc
    3 * (d6 * d2) = (3 * d6) * d2 := by ring
    _ = e6DegreeNumerator q * (q * phi1 q) := by rw [h6, h2]
    _ = unipotentDegreeNumerator q := by
      unfold e6DegreeNumerator unipotentDegreeNumerator
      ring

theorem original_division_free_codegree
    (q groupOrder chiDegree d6 d2 ambientPrimePart : ℚ)
    (h6 : 3 * d6 = e6DegreeNumerator q) (h2 : d2 = q * phi1 q)
    (hu : d6 * d2 ≠ 0)
    (hgroup : groupOrder = q ^ 120 * ambientPrimePart)
    (hJordan : chiDegree * centralizerPrimePart q = ambientPrimePart * (d6 * d2)) :
    groupOrder = chiDegree * codegree q := by
  have hcancel : codegree q * (d6 * d2) = q ^ 120 * centralizerPrimePart q := by
    apply mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0)
    calc
      3 * (codegree q * (d6 * d2)) = codegree q * (3 * (d6 * d2)) := by ring
      _ = codegree q * unipotentDegreeNumerator q := by
        rw [product_unipotent_degree q d6 d2 h6 h2]
      _ = 3 * (q ^ 120 * centralizerPrimePart q) := by
        rw [numerator_cancellation]
        ring
  apply mul_right_cancel₀ hu
  calc
    groupOrder * (d6 * d2) = q ^ 120 * (ambientPrimePart * (d6 * d2)) := by
      rw [hgroup]
      ring
    _ = q ^ 120 * (chiDegree * centralizerPrimePart q) := by rw [hJordan]
    _ = chiDegree * (q ^ 120 * centralizerPrimePart q) := by ring
    _ = chiDegree * (codegree q * (d6 * d2)) := by rw [hcancel]
    _ = (chiDegree * codegree q) * (d6 * d2) := by ring

theorem original_nat_codegree (q groupOrder chiDegree : ℕ)
    (d6 d2 ambientPrimePart : ℚ) (hchi : chiDegree ≠ 0) (hdiv : chiDegree ∣ groupOrder)
    (h6 : 3 * d6 = e6DegreeNumerator q) (h2 : d2 = q * phi1 q)
    (hu : d6 * d2 ≠ 0)
    (hgroup : (groupOrder : ℚ) = (q : ℚ) ^ 120 * ambientPrimePart)
    (hJordan : (chiDegree : ℚ) * centralizerPrimePart q = ambientPrimePart * (d6 * d2)) :
    ((groupOrder / chiDegree : ℕ) : ℚ) = codegree q := by
  have hchiQ : (chiDegree : ℚ) ≠ 0 := by exact_mod_cast hchi
  apply mul_right_cancel₀ hchiQ
  calc
    ((groupOrder / chiDegree : ℕ) : ℚ) * (chiDegree : ℚ) = (groupOrder : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    _ = (chiDegree : ℚ) * codegree q :=
      original_division_free_codegree q groupOrder chiDegree d6 d2 ambientPrimePart
        h6 h2 hu hgroup hJordan
    _ = codegree q * (chiDegree : ℚ) := mul_comm _ _

end Feit.E8CubicCodegreeArithmeticR51
