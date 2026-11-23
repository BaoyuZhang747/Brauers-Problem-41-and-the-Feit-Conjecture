import Feit.F4RationalCuspidalScalarsR31
import Feit.SameRootCyclotomicLineR29
import Feit.LocalCyclotomicRestrictionR29

/-! The literal K8 normalization and the SAME prescribed root line.
These are arithmetic deductions for the existing local joining consumer.
The map iK is later the actual completion embedding; no cohomology or
extension/return input occurs here. -/
noncomputable section
namespace Feit.F4RationalScalarLinesR32
open F4CoxeterCoefficientRowsR30 F4RationalCuspidalScalarsR31
open LocalCyclotomicRestrictionR29 CyclotomicKummerCocycle

variable {E K Ω : Type*} [Group E] [Field K] [Field Ω] [CharZero Ω]
  [Algebra ℚ K] [Algebra K Ω] [IsScalarTower ℚ K Ω]
  (iK : cyclotomicField 8 →ₐ[ℚ] K) (j : cyclotomicClosure →ₐ[ℚ] Ω)

/-- The negative row uses the original alpha, the positive sqrt2, and the
same full quotient line on both primary factors. -/
theorem minus_scalar_data (g : E) (hg : ∀ x : E, x ∈ Subgroup.zpowers g)
    (f m b : ℕ) (horder : orderOf g = 2 * f) (hmb : m * b = 2 * f)
    (hb : Odd b) (alpha : cyclotomicClosureˣ)
    (halpha : (alpha : cyclotomicClosure) ^ (2 * f) = -1) :
    let r := Units.map iK.toMonoidHom eighthRoot
    let two := Units.map iK.toMonoidHom (twoUnit 8)
    let beta := Units.map (algebraMap K Ω).toMonoidHom r ^ (3 * b) *
      Units.map j.toMonoidHom alpha ^ b
    let eta := -(alpha ^ m)
    ∃ ell : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → E →* cyclotomicClosureˣ,
      beta ^ m = Units.map (algebraMap K Ω).toMonoidHom (-((two ^ f) ^ 3)) ∧
      eta ^ b = 1 ∧
      (∀ tau, ell tau g = ratio alpha tau) ∧
      (∀ tau (sigma : Ω ≃ₐ[K] Ω), localRestriction j sigma = tau →
        j ((ell tau g ^ b : cyclotomicClosureˣ) : cyclotomicClosure) =
          sigma (beta : Ω) / (beta : Ω)) ∧
      ∀ sigma : Ω ≃ₐ[K] Ω,
        ell (localRestriction j sigma) g ^ m =
          Units.map (localRestriction j sigma).toMonoidHom eta / eta := by
  classical
  dsimp only
  let r : Kˣ := Units.map iK.toMonoidHom eighthRoot
  let two : Kˣ := Units.map iK.toMonoidHom (twoUnit 8)
  let rO : Ωˣ := Units.map (algebraMap K Ω).toMonoidHom r
  let aO : Ωˣ := Units.map j.toMonoidHom alpha
  let beta : Ωˣ := rO ^ (3 * b) * aO ^ b
  let eta : cyclotomicClosureˣ := -(alpha ^ m)
  have hfix (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
      tau ((alpha : cyclotomicClosure) ^ (2 * f)) =
        (alpha : cyclotomicClosure) ^ (2 * f) := by
    rw [halpha, map_neg, map_one]
  let ell := fun tau => SameRootCyclotomicLineR29.quotientLine hg (2 * f)
    horder alpha tau (hfix tau)
  have hell (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
      ell tau g = ratio alpha tau :=
    SameRootCyclotomicLineR29.quotientLine_generator hg (2 * f) horder alpha tau (hfix tau)
  have hr : (r : K) ^ 2 = (two : K) := by
    change iK (eighthRoot : cyclotomicField 8) ^ 2 =
      iK (twoUnit 8 : cyclotomicField 8)
    rw [← map_pow]
    exact congrArg iK (congrArg (fun u : (cyclotomicField 8)ˣ =>
      (u : cyclotomicField 8)) eighthRoot_square)
  have hrO : (rO : Ω) ^ 2 = algebraMap K Ω (two : K) := by
    change (algebraMap K Ω (r : K)) ^ 2 = _
    rw [← map_pow, hr]
  have ha : (alpha : cyclotomicClosure) ^ (m * b) = -1 := by
    rw [hmb, halpha]
  have haO : (aO : Ω) ^ (m * b) = -1 := by
    change j (alpha : cyclotomicClosure) ^ (m * b) = _
    rw [← map_pow, ha, map_neg, map_one]
  refine ⟨ell, ?_, ?_, hell, ?_, ?_⟩
  · apply Units.ext
    change ((rO : Ω) ^ (3 * b) * (aO : Ω) ^ b) ^ m =
      algebraMap K Ω (-(((two : K) ^ f) ^ 3))
    rw [map_neg, map_pow, map_pow]
    exact minus_power (rO : Ω) (aO : Ω) (algebraMap K Ω (two : K)) f m b hmb hrO haO
  · apply Units.ext
    change (-((alpha : cyclotomicClosure) ^ m)) ^ b = 1
    exact odd_twist_power (alpha : cyclotomicClosure) m b hb ha
  · intro tau sigma hsigma
    rw [hell, ← hsigma]
    change j ((ratio alpha (localRestriction j sigma) : cyclotomicClosure) ^ b) =
      sigma ((rO : Ω) ^ (3 * b) * (aO : Ω) ^ b) /
        ((rO : Ω) ^ (3 * b) * (aO : Ω) ^ b)
    rw [map_pow, ratio_val, localRestriction_ratio]
    exact (minus_ratio (rO : Ω) (aO : Ω) b rO.ne_zero sigma.toRingEquiv
      (sigma.commutes (r : K))).symm
  · intro sigma
    rw [hell]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
      Units.coe_map, Units.val_neg]
    change (ratio alpha (localRestriction j sigma) : cyclotomicClosure) ^ m =
      localRestriction j sigma (-((alpha : cyclotomicClosure) ^ m)) /
        (-((alpha : cyclotomicClosure) ^ m))
    rw [ratio_val]
    exact (odd_twist_ratio (alpha : cyclotomicClosure) m
      (localRestriction j sigma).toRingEquiv).symm

/-- Both positive rows have alpha=1 and the trivial full line. -/
theorem plus_scalar_data (g : E) (f m b : ℕ) (hmb : m * b = 2 * f) :
    let two := Units.map iK.toMonoidHom (twoUnit 8)
    let beta := Units.map (algebraMap K Ω).toMonoidHom two ^ (3 * b)
    let eta : cyclotomicClosureˣ := 1
    ∃ ell : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → E →* cyclotomicClosureˣ,
      beta ^ m = Units.map (algebraMap K Ω).toMonoidHom ((two ^ f) ^ 6) ∧
      eta ^ b = 1 ∧
      (∀ tau, ell tau g = ratio 1 tau) ∧
      (∀ tau (sigma : Ω ≃ₐ[K] Ω), localRestriction j sigma = tau →
        j ((ell tau g ^ b : cyclotomicClosureˣ) : cyclotomicClosure) =
          sigma (beta : Ω) / (beta : Ω)) ∧
      ∀ sigma : Ω ≃ₐ[K] Ω,
        ell (localRestriction j sigma) g ^ m =
          Units.map (localRestriction j sigma).toMonoidHom eta / eta := by
  classical
  dsimp only
  let two : Kˣ := Units.map iK.toMonoidHom (twoUnit 8)
  let beta : Ωˣ := Units.map (algebraMap K Ω).toMonoidHom two ^ (3 * b)
  refine ⟨fun _ => 1, ?_, one_pow b, ?_, ?_, ?_⟩
  · apply Units.ext
    change ((algebraMap K Ω (two : K)) ^ (3 * b)) ^ m =
      algebraMap K Ω (((two : K) ^ f) ^ 6)
    rw [map_pow, map_pow]
    exact plus_power (algebraMap K Ω (two : K)) f m b hmb
  · intro tau
    simp only [MonoidHom.one_apply, ratio, map_one, div_one]
  · intro tau sigma _
    simp only [MonoidHom.one_apply, one_pow, Units.val_one]
    change j (1 : cyclotomicClosure) = sigma (beta : Ω) / (beta : Ω)
    have hfix : sigma (beta : Ω) = (beta : Ω) := by
      change sigma ((algebraMap K Ω (two : K)) ^ (3 * b)) = _
      rw [map_pow, sigma.commutes]
      rfl
    rw [map_one, hfix, div_self beta.ne_zero]
  · intro sigma
    simp only [MonoidHom.one_apply, one_pow, map_one, div_one]

end Feit.F4RationalScalarLinesR32
