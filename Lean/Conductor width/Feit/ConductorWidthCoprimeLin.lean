import Feit.InvariantProjectiveCocycle
import Feit.ProjectiveCochains
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Group

/-! Actual linearization of two finite-dimensional projective operator
families with the same factor and coprime dimensions. The correcting
cochain is constructed from their determinants; the resulting ordinary
representation is on the original group and original vector space. -/

noncomputable section
namespace Feit.ConductorWidthWeil

open CyclicIrreducibleExtension InvariantCharacterIntertwiners ProjectiveCochains

variable {Q V W : Type*} [Monoid Q]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem determinant_factor (a : Q → Q → ℂˣ)
    (P : Q → (Module.End ℂ V)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y)) (x y : Q) :
    coboundary (fun x => determinant (P x)) x y = a x y ^ Module.finrank ℂ V := by
  apply (div_eq_iff_eq_mul).mpr
  have hs : determinant (scalarUnit (V := V) (a x y)) =
      a x y ^ Module.finrank ℂ V := by
    apply Units.ext
    simp only [determinant_coe, scalarUnit_coe, LinearMap.det_smul, map_one,
      mul_one, Units.val_pow_eq_pow_val]
  simpa only [map_mul, hs] using congrArg determinant (hP x y)

theorem coboundary_mul_zpow (b c : Q → ℂˣ) (s t : ℤ) (x y : Q) :
    coboundary (fun x => b x ^ s * c x ^ t) x y =
      coboundary b x y ^ s * coboundary c x y ^ t := by
  simp only [coboundary, div_zpow, mul_zpow, div_eq_mul_inv, mul_inv_rev, inv_zpow]
  ac_rfl

/-- Bézout combines two actual determinant coboundaries. -/
theorem exists_coboundary_of_coprime_factors (a : Q → Q → ℂˣ)
    (P : Q → (Module.End ℂ V)ˣ) (T : Q → (Module.End ℂ W)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y))
    (hT : ∀ x y, T x * T y = scalarUnit (a x y) * T (x * y))
    (hP1 : P 1 = 1) (hT1 : T 1 = 1)
    (hcop : (Module.finrank ℂ V).Coprime (Module.finrank ℂ W)) :
    ∃ b : Q → ℂˣ, b 1 = 1 ∧ ∀ x y, coboundary b x y = a x y := by
  let m := Module.finrank ℂ V
  let n := Module.finrank ℂ W
  let b := fun x => determinant (P x) ^ m.gcdA n * determinant (T x) ^ m.gcdB n
  refine ⟨b, by simp only [b, hP1, hT1, map_one, one_zpow, one_mul], ?_⟩
  intro x y
  change coboundary (fun x => determinant (P x) ^ m.gcdA n *
    determinant (T x) ^ m.gcdB n) x y = _
  rw [coboundary_mul_zpow, determinant_factor a P hP, determinant_factor a T hT]
  have hbez : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab]
    exact_mod_cast hcop
  change (a x y ^ m) ^ m.gcdA n * (a x y ^ n) ^ m.gcdB n = _
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, hbez, zpow_one]

/-- Scalar correction is multiplicative on the original group. -/
def correctedUnits (a : Q → Q → ℂˣ) (P : Q → (Module.End ℂ V)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y))
    (hP1 : P 1 = 1) (b : Q → ℂˣ) (hb1 : b 1 = 1)
    (hb : ∀ x y, coboundary b x y = a x y) : Q →* (Module.End ℂ V)ˣ where
  toFun x := scalarUnit ((b x)⁻¹) * P x
  map_one' := by simp [hb1, hP1]
  map_mul' x y := by
    have hf : b x * b y = a x y * b (x * y) := (div_eq_iff_eq_mul).mp (hb x y)
    calc
      scalarUnit ((b (x * y))⁻¹) * P (x * y) =
          (scalarUnit ((b x)⁻¹) * scalarUnit ((b y)⁻¹)) * (P x * P y) := by
        rw [hP]
        have hs : scalarUnit (V := V) ((b (x * y))⁻¹) =
            (scalarUnit ((b x)⁻¹) * scalarUnit ((b y)⁻¹)) * scalarUnit (a x y) := by
          rw [← map_mul, ← map_mul]
          apply congrArg (scalarUnit (V := V))
          rw [← mul_inv, hf]
          simp [mul_inv_rev, mul_comm, mul_left_comm]
        rw [hs]
        simp only [mul_assoc]
      _ = (scalarUnit ((b x)⁻¹) * P x) * (scalarUnit ((b y)⁻¹) * P y) := by
        have hc := (scalarUnit_commute ((b y)⁻¹) (P x)).eq
        calc
          _ = scalarUnit ((b x)⁻¹) * (scalarUnit ((b y)⁻¹) * P x) * P y := by group
          _ = _ := by rw [hc]; group

theorem exists_linearization_of_coprime_factors (a : Q → Q → ℂˣ)
    (P : Q → (Module.End ℂ V)ˣ) (T : Q → (Module.End ℂ W)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y))
    (hT : ∀ x y, T x * T y = scalarUnit (a x y) * T (x * y))
    (hP1 : P 1 = 1) (hT1 : T 1 = 1)
    (hcop : (Module.finrank ℂ V).Coprime (Module.finrank ℂ W)) :
    ∃ b : Q → ℂˣ, ∃ R : Representation ℂ Q V,
      b 1 = 1 ∧ ∀ x, R x = (b x : ℂ)⁻¹ • (P x : Module.End ℂ V) := by
  obtain ⟨b, hb1, hb⟩ := exists_coboundary_of_coprime_factors a P T hP hT hP1 hT1 hcop
  let R := (Units.coeHom (Module.End ℂ V)).comp (correctedUnits a P hP hP1 b hb1 hb)
  refine ⟨b, R, hb1, ?_⟩
  intro x
  change (scalarUnit ((b x)⁻¹) * P x : (Module.End ℂ V)ˣ).val = _
  simp only [Units.val_mul, scalarUnit_coe, Units.val_inv_eq_inv_val,
    smul_mul_assoc, one_mul]

end Feit.ConductorWidthWeil
