import Feit.E6ConcreteFullTwistR43

/-! Construct the actual longest-word unit and normalized correction on the
same simple Hecke component. Invertibility and the normalized square are
derived from the original full-twist proof, with concrete scalar choices
supplied by E6PartitionNormalizationR43. No unit or scalar-square conclusion
is an independent premise. -/
noncomputable section
namespace Feit.E6SeminormalCorrectionR43
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6FullTwistNormalizationR43

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def unitOfScalarSquare (D : A) (c : K) (hc : c ≠ 0)
    (hD : D ^ 2 = c ^ 2 • (1 : A)) : Aˣ where
  val := D
  inv := (c ^ 2)⁻¹ • D
  val_inv := by
    rw [mul_smul_comm, ← pow_two, hD, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]
  inv_val := by
    rw [smul_mul_assoc, ← pow_two, hD, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]

end Algebra

variable {K A V Tab : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V]
  (mu : PartitionOf 6) (q : K) (hq : q ≠ 0)
  (H : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] A)
  (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K V) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k, (1 + (q - 1) • sigma (H (E6ConcreteFullTwistR43.additive q k))) (b t) =
    q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)

include hq hsigma hseminormal hcq in
theorem component_square :
    H (TypeA5FullTwistProductR43.delta q) ^ 2 = c ^ 2 • (1 : A) := by
  rw [hcq]
  exact E6ConcreteFullTwistR43.full_twist_component mu q hq b labels H sigma hsigma hseminormal

/-- Its value is exactly the image of the original longest word. -/
def componentLongestUnit : Aˣ :=
  unitOfScalarSquare (H (TypeA5FullTwistProductR43.delta q)) c hc
    (component_square mu q hq H sigma hsigma b labels hseminormal c hcq)

theorem componentLongestUnit_val :
    (componentLongestUnit mu q hq H sigma hsigma b labels hseminormal c hc hcq).val =
      H (TypeA5FullTwistProductR43.delta q) := rfl

/-- The actual B=T/c used in the graph correction. -/
def componentCorrection : Aˣ :=
  normalizedUnit
    (componentLongestUnit mu q hq H sigma hsigma b labels hseminormal c hc hcq) c hc

theorem componentCorrection_val :
    (componentCorrection mu q hq H sigma hsigma b labels hseminormal c hc hcq).val =
      c⁻¹ • H (TypeA5FullTwistProductR43.delta q) := rfl

theorem componentCorrection_square :
    componentCorrection mu q hq H sigma hsigma b labels hseminormal c hc hcq ^ 2 = 1 :=
  normalized_square _ c hc
    (component_square mu q hq H sigma hsigma b labels hseminormal c hcq)

end Feit.E6SeminormalCorrectionR43
