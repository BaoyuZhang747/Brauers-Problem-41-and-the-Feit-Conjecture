import Feit.ConductorWidthSympGaloisC
import Feit.ConductorWidthWeilOuterSimilitude
import Feit.ConductorWidthCentralQuadraticGalois

/-! The literal quadratic central projector average has the expected
Galois covariance on the graph coset of the actual symplectic realization. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2

section Average
variable {Z G : Type*} [Group Z] [Fintype Z] [Group G]

def linearWeightedAverage (i : Z →* G) (κ : Z →* ℂˣ) (f : G → ℂ) (g : G) : ℂ :=
  (Nat.card Z : ℂ)⁻¹ * ∑ z : Z, (κ z⁻¹ : ℂ) * f (i z * g)

theorem linearWeightedAverage_mul (i : Z →* G) (κ : Z →* ℂˣ) (f : G → ℂ)
    (c : Z) (g : G) :
    linearWeightedAverage i κ f (i c * g) = (κ c : ℂ) * linearWeightedAverage i κ f g := by
  have hs : (∑ z : Z, (κ z⁻¹ : ℂ) * f (i z * (i c * g))) =
      (κ c : ℂ) * ∑ z : Z, (κ z⁻¹ : ℂ) * f (i z * g) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight c)
      (fun z => (κ z⁻¹ : ℂ) * f (i z * (i c * g)))
      (fun z => (κ c : ℂ) * ((κ z⁻¹ : ℂ) * f (i z * g))) ?_
    intro z
    change (κ z⁻¹ : ℂ) * f (i z * (i c * g)) =
      (κ c : ℂ) * ((κ (z * c)⁻¹ : ℂ) * f (i (z * c) * g))
    have hk : (κ c : ℂ) * (κ (z * c)⁻¹ : ℂ) = (κ z⁻¹ : ℂ) := by
      simp only [mul_inv_rev, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (κ c)), one_mul]
    rw [← mul_assoc (κ c : ℂ) (κ (z * c)⁻¹ : ℂ) (f (i (z * c) * g)),
      hk, map_mul, mul_assoc]
  unfold linearWeightedAverage
  rw [hs]
  ring

end Average

variable (q : ℕ) [Fact q.Prime]
local instance quadraticProjectorGaloisFintypeNormOne : Fintype (normOne q) := Fintype.ofFinite _

def quadraticProjectorTrace (hq : Admissible q) (g : Symp q) : ℂ :=
  linearWeightedAverage ((unitarySymp q).comp (scalarHom q)) (centralQuadratic q hq)
    (sympWeilRepresentation q hq).character g

theorem centralQuadratic_fixed (hq : Admissible q) (τ : ℂ ≃+* ℂ) (z : normOne q) :
    τ (centralQuadratic q hq z : ℂ) = (centralQuadratic q hq z : ℂ) := by
  rw [centralQuadratic_apply]
  split_ifs <;> simp only [map_one, map_neg]

theorem quadraticProjectorTrace_galois (hq : Admissible q) (τ : ℂ ≃+* ℂ)
    (a : (ZMod q)ˣ)
    (ha : ∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z))
    (g : Symp q) :
    τ (quadraticProjectorTrace q hq g) = quadraticProjectorTrace q hq (normSymp q a g) := by
  unfold quadraticProjectorTrace linearWeightedAverage
  simp only [map_mul, map_inv₀, map_natCast, map_sum, centralQuadratic_fixed]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [sympWeil_character_galois_of_primeCharacter q hq τ a ha, map_mul,
    MonoidHom.comp_apply, normSymp_unitary]

theorem quadraticProjectorTrace_scalar (hq : Admissible q) (c : normOne q) (g : Symp q) :
    quadraticProjectorTrace q hq (unitarySymp q (scalarHom q c) * g) =
      (centralQuadratic q hq c : ℂ) * quadraticProjectorTrace q hq g :=
  linearWeightedAverage_mul _ _ _ c g

theorem quadraticProjectorTrace_outer_galois (hq : Admissible q) (τ : ℂ ≃+* ℂ)
    (a : (ZMod q)ˣ)
    (ha : ∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z))
    (s : SU3 q) :
    τ (quadraticProjectorTrace q hq (outerSymp q * unitarySymp q (specialInclusion q s))) =
      (quadraticChar (ZMod q) (a : ZMod q) : ℂ) *
        quadraticProjectorTrace q hq (outerSymp q * unitarySymp q (specialInclusion q s)) := by
  rw [quadraticProjectorTrace_galois q hq τ a ha, map_mul, normSymp_outer, normSymp_unitary,
    mul_assoc, quadraticProjectorTrace_scalar, centralQuadratic_outerScalar]

end Feit.ConductorWidthWeil

