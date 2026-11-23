import Feit.E6HeckeJointExtensionR43
import Feit.HeckePrescribedSplittingInputR28

/-! The concrete scalar normalization in split E6 Step 2. A precise full-twist
square gives the SAME normalized longest-word unit; its inner action is
unchanged. Even exponents use a rational scalar; odd exponents use the literal
field Q(sqrt(q)). No Hecke full-twist identity or constituent census is assumed
as a new theorem here: those are separately supplied/checked inputs. -/
noncomputable section
namespace Feit.E6FullTwistNormalizationR43
open Representation HeckeBlockCorrectionR14

section Normalization
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- B=T/c, on the actual Hecke component, with its explicit inverse. -/
def normalizedUnit (T : Aˣ) (c : K) (hc : c ≠ 0) : Aˣ where
  val := c⁻¹ • T.val
  inv := c • T.inv
  val_inv := by rw [smul_mul_smul_comm, T.val_inv, inv_mul_cancel₀ hc, one_smul]
  inv_val := by rw [smul_mul_smul_comm, T.inv_val, mul_inv_cancel₀ hc, one_smul]

theorem normalized_square (T : Aˣ) (c : K) (hc : c ≠ 0)
    (hT : T.val ^ 2 = c ^ 2 • (1 : A)) : normalizedUnit T c hc ^ 2 = 1 := by
  apply Units.ext
  change (c⁻¹ • T.val) ^ 2 = (1 : A)
  rw [smul_pow, hT, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]

theorem normalized_conjugation (T : Aˣ) (c : K) (hc : c ≠ 0) (a : A) :
    (normalizedUnit T c hc).val * a * (normalizedUnit T c hc).inv = T.val * a * T.inv := by
  change (c⁻¹ • T.val) * a * (c • T.inv) = _
  rw [smul_mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]

theorem normalized_fullTwist (T : Aˣ) (q c : K) (r : ℕ) (hc : c ≠ 0)
    (hcq : c ^ 2 = q ^ r) (hT : T.val ^ 2 = q ^ r • (1 : A)) :
    normalizedUnit T c hc ^ 2 = 1 :=
  normalized_square T c hc (by simpa only [hcq] using hT)

end Normalization

section Fields

abbrev quadraticField (q : ℕ) := HeckePrescribedSplittingInputR28.quadraticField q

def rootElement (q : ℕ) : quadraticField q :=
  ⟨(Real.sqrt (q : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

theorem rootElement_square (q : ℕ) : rootElement q ^ 2 = (q : quadraticField q) := by
  apply Subtype.ext
  change (Real.sqrt (q : ℝ) : ℂ) ^ 2 = (q : ℂ)
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)

theorem rootElement_ne_zero (q : ℕ) (hq : 0 < q) : rootElement q ≠ 0 := by
  intro hz
  have h := rootElement_square q
  rw [hz, zero_pow (by decide)] at h
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq) : (q : quadraticField q) ≠ 0) h.symm

def rationalScalar (q k : ℕ) : ℚ := (q : ℚ) ^ k

theorem rationalScalar_square (q k : ℕ) : rationalScalar q k ^ 2 = (q : ℚ) ^ (2 * k) := by
  simp only [rationalScalar, ← pow_mul, Nat.mul_comm k 2]

theorem rationalScalar_ne_zero (q k : ℕ) (hq : 0 < q) : rationalScalar q k ≠ 0 :=
  pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq))

def quadraticScalar (q k : ℕ) : quadraticField q := (q : quadraticField q) ^ k * rootElement q

theorem quadraticScalar_square (q k : ℕ) :
    quadraticScalar q k ^ 2 = (q : quadraticField q) ^ (2 * k + 1) := by
  rw [quadraticScalar, mul_pow, rootElement_square, ← pow_mul, Nat.mul_comm k 2,
    pow_add, pow_one]

theorem quadraticScalar_ne_zero (q k : ℕ) (hq : 0 < q) : quadraticScalar q k ≠ 0 :=
  mul_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq))) (rootElement_ne_zero q hq)

/-- Every even full-twist exponent gives a correction over Q itself. -/
theorem rational_fullTwist {A : Type*} [Ring A] [Algebra ℚ A]
    (q k : ℕ) (hq : 0 < q) (T : Aˣ)
    (hT : T.val ^ 2 = (q : ℚ) ^ (2 * k) • (1 : A)) :
    normalizedUnit T (rationalScalar q k) (rationalScalar_ne_zero q k hq) ^ 2 = 1 :=
  normalized_fullTwist T (q : ℚ) _ (2 * k) _ (rationalScalar_square q k) hT

/-- Every odd full-twist exponent gives the literal Q(sqrt(q)) correction. -/
theorem quadratic_fullTwist {A : Type*} [Ring A] (q k : ℕ) [Algebra (quadraticField q) A]
    (hq : 0 < q) (T : Aˣ)
    (hT : T.val ^ 2 = (q : quadraticField q) ^ (2 * k + 1) • (1 : A)) :
    normalizedUnit T (quadraticScalar q k) (quadraticScalar_ne_zero q k hq) ^ 2 = 1 :=
  normalized_fullTwist T (q : quadraticField q) _ (2 * k + 1) _ (quadraticScalar_square q k) hT

end Fields

section Acting
variable {K G V A : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (alpha : A →ₐ[K] IntertwiningMap rho rho) (T : Aˣ) (c : K) (hc : c ≠ 0)

/-- Normalization changes no inner action on the actual representation. -/
theorem acting_normalized_conjugation (a : A) :
    (actingUnit rho alpha (normalizedUnit T c hc)).val * actionMap rho alpha a *
      (actingUnit rho alpha (normalizedUnit T c hc)).inv =
        (actingUnit rho alpha T).val * actionMap rho alpha a * (actingUnit rho alpha T).inv := by
  change actionMap rho alpha (normalizedUnit T c hc).val * actionMap rho alpha a *
    actionMap rho alpha (normalizedUnit T c hc).inv =
      actionMap rho alpha T.val * actionMap rho alpha a * actionMap rho alpha T.inv
  simpa only [map_mul] using
    congrArg (actionMap rho alpha) (normalized_conjugation T c hc a)

theorem acting_normalized_inv_apply (x : V) :
    (actingUnit rho alpha (normalizedUnit T c hc)).inv x = c • (actingUnit rho alpha T).inv x := by
  change actionMap rho alpha (c • T.inv) x = _
  rw [map_smul]
  rfl

variable (Gamma : (Module.End K V)ˣ)
  (hinner : ∀ a : A,
    Gamma.val * actionMap rho alpha a * Gamma.inv =
      (actingUnit rho alpha T).val * actionMap rho alpha a * (actingUnit rho alpha T).inv)

include hinner in
/-- The exact manuscript operator c*T^-1*Gamma, with the original Gamma. -/
theorem corrected_formula (x : V) :
    (corrected rho alpha Gamma (normalizedUnit T c hc)).val x =
      c • (actingUnit rho alpha T).inv (Gamma.val x) := by
  rw [corrected_apply]
  change Gamma.val ((actingUnit rho alpha (normalizedUnit T c hc)).inv x) = _
  rw [acting_normalized_inv_apply, map_smul]
  have h := (acting_commute rho alpha Gamma T hinner).inv_right
  have hv := LinearMap.congr_fun (congrArg Units.val h.eq) x
  exact congrArg (fun y => c • y) hv

end Acting
end Feit.E6FullTwistNormalizationR43
