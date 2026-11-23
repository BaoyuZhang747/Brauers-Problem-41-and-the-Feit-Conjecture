import Feit.ConductorWidthWeilExists
import Feit.ConductorWidthWeylFixed
import Feit.ConductorWidthUnitaryTrace

/-! The absolute-square formula for the constructed original GU3 action.
The exponent is the eigenspace dimension of the actual unitary matrix.
Exact unitary Weil signs remain a separate obligation. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2

variable (q : ℕ) [Fact q.Prime]

def fixedEigenspaceEquiv (g : GU3 q) :
    {v : Space q // unitaryVector q g v = v} ≃
      Module.End.eigenspace (operator q g) (1 : QuadraticField q) where
  toFun v := ⟨v.val, by
    rw [Module.End.mem_eigenspace_iff]
    change g.val.val.mulVec v.val = (1 : QuadraticField q) • v.val
    have hv := v.property
    change g.val.val.mulVec v.val = v.val at hv
    simpa only [one_smul] using hv⟩
  invFun v := ⟨v.val, by
    have h := Module.End.mem_eigenspace_iff.mp v.property
    change g.val.val.mulVec v.val = (1 : QuadraticField q) • v.val at h
    change g.val.val.mulVec v.val = v.val
    simpa only [one_smul] using h⟩
  left_inv v := rfl
  right_inv v := rfl

theorem unitary_fixed_card (g : GU3 q) :
    Nat.card {v : Space q // unitaryVector q g v = v} =
      (q ^ 2) ^ eigenDimension q g 1 := by
  have hK : Nat.card (QuadraticField q) = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), quadratic_degree, Nat.card_zmod]
  rw [Nat.card_congr (fixedEigenspaceEquiv q g),
    Module.natCard_eq_pow_finrank (K := QuadraticField q), hK]
  rfl

theorem unitary_linear_character_product (hq : Admissible q) (g : GU3 q) :
    (unitaryLinearRepresentation q hq).character g⁻¹ *
      (unitaryLinearRepresentation q hq).character g =
      ((q ^ 2) ^ eigenDimension q g 1 : ℂ) := by
  letI : Fintype (Space q) := Fintype.ofFinite _
  classical
  have hcard : Fintype.card (Space q) = (q ^ 3) ^ 2 := by
    calc
      Fintype.card (Space q) = q ^ 6 := by
        simpa only [Nat.card_eq_fintype_card] using space_card q
      _ = (q ^ 3) ^ 2 := by ring
  have h := weyl_character_product (symplectic q) (symplectic_alternating q)
    (primeCharacter q) (fun v => heisenbergRepresentation q hq (lift q v))
    (heisenbergRepresentation_lift_mul q hq) (q ^ 3)
    (pow_pos (Fact.out : q.Prime).pos 3)
    (fun v => by simpa only [Nat.cast_pow] using heisenbergRepresentation_lift_trace q hq v)
    hcard (representation_space_dimension q hq) (unitaryLinearRepresentation q hq) g
    (unitaryVector q g) (fun v => by
      simpa only [unitaryAction_lift] using unitaryLinearRepresentation_covariance q hq g (lift q v))
  rw [Fintype.card_eq_nat_card, unitary_fixed_card] at h
  simpa only [Nat.cast_pow] using h

theorem unitary_linear_character_normSq (hq : Admissible q) (g : GU3 q) :
    (Complex.normSq ((unitaryLinearRepresentation q hq).character g) : ℂ) =
      ((q ^ 2) ^ eigenDimension q g 1 : ℂ) := by
  have h := unitary_linear_character_product q hq g
  rw [ComplexCharacterConjugation.character_inv] at h
  simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h

end Feit.ConductorWidthWeil
