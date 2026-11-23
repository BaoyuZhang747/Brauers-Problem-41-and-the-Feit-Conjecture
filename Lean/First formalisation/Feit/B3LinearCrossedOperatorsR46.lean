import Feit.B3LinearA2FullTwistR46

/-! The SAME crossed Hecke operator C=T_w0^-1*J in linear B3 Step1.
The braid and the two original Howlett--Lehrer cross relations imply
centrality and the square identity. On the original seminormal component
the preceding native A2 calculation then gives C^2=1,q^3,q^6. No corrected
central operator, involution or scalar-square outcome is a source premise.
The literal HL operator dictionary and J^2=q^6 remain precise inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearCrossedOperatorsR46

section Group
variable {G : Type*} [Group G] (a b j : G)
  (hbraid : a * b * a = b * a * b)
  (hja : j * a = b * j) (hjb : j * b = a * j)

def longest : G := a * b * a
def corrected : G := (longest a b)⁻¹ * j

include hbraid in
theorem longest_left : longest a b * a = b * longest a b := by
  change (a * b * a) * a = b * (a * b * a)
  calc
    _ = (b * a * b) * a := by rw [hbraid]
    _ = b * (a * b * a) := by simp only [mul_assoc]

include hbraid in
theorem longest_right : longest a b * b = a * longest a b := by
  change (a * b * a) * b = a * (a * b * a)
  calc
    _ = a * (b * a * b) := by simp only [mul_assoc]
    _ = a * (a * b * a) := by rw [hbraid]

include hbraid hja hjb in
theorem j_commutes_longest : Commute j (longest a b) := by
  change j * (a * b * a) = (a * b * a) * j
  calc
    _ = (j * a) * b * a := by simp only [mul_assoc]
    _ = (b * j) * b * a := by rw [hja]
    _ = b * (j * b) * a := by simp only [mul_assoc]
    _ = b * (a * j) * a := by rw [hjb]
    _ = b * a * (j * a) := by simp only [mul_assoc]
    _ = b * a * (b * j) := by rw [hja]
    _ = (b * a * b) * j := by simp only [mul_assoc]
    _ = (a * b * a) * j := by rw [hbraid]

include hbraid hja in
theorem corrected_commutes_left : Commute (corrected a b j) a := by
  have hm : (longest a b)⁻¹ * b = a * (longest a b)⁻¹ := by
    apply mul_left_cancel (a := longest a b)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_assoc, longest_left a b hbraid, mul_assoc, mul_inv_cancel, mul_one]
  change ((longest a b)⁻¹ * j) * a = a * ((longest a b)⁻¹ * j)
  rw [mul_assoc, hja, ← mul_assoc, hm, mul_assoc]

include hbraid hjb in
theorem corrected_commutes_right : Commute (corrected a b j) b := by
  have hm : (longest a b)⁻¹ * a = b * (longest a b)⁻¹ := by
    apply mul_left_cancel (a := longest a b)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_assoc, longest_right a b hbraid, mul_assoc, mul_inv_cancel, mul_one]
  change ((longest a b)⁻¹ * j) * b = b * ((longest a b)⁻¹ * j)
  rw [mul_assoc, hjb, ← mul_assoc, hm, mul_assoc]

include hbraid hja hjb in
theorem corrected_square :
    corrected a b j ^ 2 = (longest a b ^ 2)⁻¹ * j ^ 2 := by
  have hc := (j_commutes_longest a b j hbraid hja hjb).symm.inv_left
  simpa only [corrected, inv_pow] using hc.mul_pow 2

include hbraid hja hjb in
theorem longest_square_times_corrected_square :
    longest a b ^ 2 * corrected a b j ^ 2 = j ^ 2 := by
  rw [corrected_square a b j hbraid hja hjb, ← mul_assoc, mul_inv_cancel, one_mul]

theorem field_commutes (phi : G) (ha : Commute phi a) (hb : Commute phi b)
    (hj : Commute phi j) : Commute phi (corrected a b j) :=
  ((ha.mul_right hb).mul_right ha).inv_right.mul_right hj

end Group

def residualExponent (shape : Fin 3) : ℕ := 6 - B3LinearA2FullTwistR46.exponent shape

theorem exponent_split (shape : Fin 3) :
    B3LinearA2FullTwistR46.exponent shape + residualExponent shape = 6 := by
  fin_cases shape <;> decide

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  (shape : Fin 3) (q : K) (hq : q ≠ 0) (a b j : Aˣ)
  (hbraid : a * b * a = b * a * b)
  (hja : j * a = b * j) (hjb : j * b = a * j)

include hq hbraid hja hjb in
theorem corrected_square_scalar
    (hT : ((longest a b : Aˣ) : A) ^ 2 = q ^ B3LinearA2FullTwistR46.exponent shape • (1 : A))
    (hJ : (j : A) ^ 2 = q ^ 6 • (1 : A)) :
    ((corrected a b j : Aˣ) : A) ^ 2 = q ^ residualExponent shape • (1 : A) := by
  have hu := congrArg (fun u : Aˣ => (u : A))
    (longest_square_times_corrected_square a b j hbraid hja hjb)
  change ((longest a b : Aˣ) : A) ^ 2 * ((corrected a b j : Aˣ) : A) ^ 2 = (j : A) ^ 2 at hu
  rw [hT, hJ, smul_mul_assoc, one_mul] at hu
  have hp : q ^ 6 • (1 : A) =
      q ^ B3LinearA2FullTwistR46.exponent shape •
        (q ^ residualExponent shape • (1 : A)) := by
    rw [smul_smul, ← pow_add, exponent_split]
  have hh := congrArg (fun x : A => (q ^ B3LinearA2FullTwistR46.exponent shape)⁻¹ • x)
    (hu.trans hp)
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul, one_smul] using hh

include hq hbraid hja hjb in
theorem original_corrected_square {V Tab : Type*} [AddCommGroup V] [Module K V]
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (basis : Module.Basis Tab K V) (labels : Tab → Equiv.Perm (Fin 3))
    (hMurphy : ∀ t k, sigma (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis t) =
      q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels t k)) • basis t)
    (hJ : (j : A) ^ 2 = q ^ 6 • (1 : A)) :
    ((corrected a b j : Aˣ) : A) ^ 2 = q ^ residualExponent shape • (1 : A) := by
  have hab : (a : A) * b * a = (b : A) * a * b :=
    congrArg (fun u : Aˣ => (u : A)) hbraid
  have hT : ((longest a b : Aˣ) : A) ^ 2 = q ^ B3LinearA2FullTwistR46.exponent shape • (1 : A) :=
    B3LinearA2FullTwistR46.original_component_square shape q hq (a : A) (b : A)
      hab sigma hsigma basis labels hMurphy
  exact corrected_square_scalar shape q hq a b j hbraid hja hjb hT hJ

end Algebra
end Feit.B3LinearCrossedOperatorsR46
