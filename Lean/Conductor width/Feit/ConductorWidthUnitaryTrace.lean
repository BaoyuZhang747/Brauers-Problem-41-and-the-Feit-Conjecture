import Feit.ConductorWidthUnitaryRestriction
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
The actual-matrix rational function in the zero central component of
Tiep--Zalesskii (1997), Lemma 4.1, p.151, specialized to rank three.
Only a class function and its value at the identity are constructed here.
Neither ordinary nor integral virtual characterhood is asserted.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

abbrev NaturalSpace := Fin 3 → QuadraticField q

def operatorUnit : GU3 q →* LinearMap.GeneralLinearGroup (QuadraticField q) (NaturalSpace q) :=
  Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (GU3 q).subtype

def operator : Representation (QuadraticField q) (GU3 q) (NaturalSpace q) :=
  (Units.coeHom _).comp (operatorUnit q)

private theorem operator_inv_apply (h : GU3 q) (x : NaturalSpace q) :
    operator q h⁻¹ (operator q h x) = x := by
  change (operator q h⁻¹ * operator q h) x = x
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

private theorem operator_conj_apply (h g : GU3 q) (x : NaturalSpace q) :
    operator q (h * g * h⁻¹) (operator q h x) = operator q h (operator q g x) := by
  change (operator q (h * g * h⁻¹) * operator q h) x =
    (operator q h * operator q g) x
  rw [← map_mul, ← map_mul, inv_mul_cancel_right]

def conjugateEigenspaceEquiv (h g : GU3 q) (z : QuadraticField q) :
    Module.End.eigenspace (operator q g) z ≃ₗ[QuadraticField q]
      Module.End.eigenspace (operator q (h * g * h⁻¹)) z where
  toFun x := ⟨operator q h x, by
    rw [Module.End.mem_eigenspace_iff]
    rw [operator_conj_apply, Module.End.mem_eigenspace_iff.mp x.property, map_smul]⟩
  invFun x := ⟨operator q h⁻¹ x, by
    rw [Module.End.mem_eigenspace_iff]
    have he := operator_conj_apply q h⁻¹ (h * g * h⁻¹) x
    simp only [inv_inv, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] at he
    have hx := Module.End.mem_eigenspace_iff.mp x.property
    simp only [mul_assoc] at hx
    rw [he, hx, map_smul]⟩
  left_inv x := Subtype.ext (operator_inv_apply q h x)
  right_inv x := Subtype.ext (by simpa using operator_inv_apply q h⁻¹ x)
  map_add' x y := Subtype.ext ((operator q h).map_add x y)
  map_smul' a x := Subtype.ext ((operator q h).map_smul a x)

/-- Dimension of the eigenspace of the original matrix over its own field. -/
def eigenDimension (g : GU3 q) (z : normOne q) : ℕ :=
  Module.finrank (QuadraticField q)
    (Module.End.eigenspace (operator q g) (z.val : QuadraticField q))

theorem eigenDimension_conjugate (h g : GU3 q) (z : normOne q) :
    eigenDimension q (h * g * h⁻¹) z = eigenDimension q g z :=
  (conjugateEigenspaceEquiv q h g z.val).finrank_eq.symm

private theorem eigenspace_identity (z : normOne q) :
    Module.End.eigenspace (operator q 1) (z.val : QuadraticField q) =
      if z = 1 then ⊤ else ⊥ := by
  rw [map_one]
  by_cases hz : z = 1
  · subst z
    ext x
    simp
  · rw [if_neg hz]
    have hzv : (z.val : QuadraticField q) ≠ 1 := by
      intro he
      exact hz (Subtype.ext (Units.ext he))
    ext x
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_bot]
    change x = (z.val : QuadraticField q) • x ↔ x = 0
    constructor
    · intro hx
      have hs : (1 - (z.val : QuadraticField q)) • x = 0 := by
        rw [sub_smul, one_smul, ← hx, sub_self]
      exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hzv.symm)
    · rintro rfl
      simp

theorem eigenDimension_one (z : normOne q) :
    eigenDimension q 1 z = if z = 1 then 3 else 0 := by
  by_cases hz : z = 1
  · have he : Module.End.eigenspace (operator q 1) (z.val : QuadraticField q) = ⊤ := by
      simpa only [if_pos hz] using eigenspace_identity q z
    rw [eigenDimension, he, finrank_top, if_pos hz]
    simp [NaturalSpace]
  · have he : Module.End.eigenspace (operator q 1) (z.val : QuadraticField q) = ⊥ := by
      simpa only [if_neg hz] using eigenspace_identity q z
    rw [eigenDimension, he, if_neg hz]
    simp

local instance : Fintype (normOne q) := Fintype.ofFinite _

/-- The rational rank-three zero-central-component formula, before
characterhood. Its eigenvalue parameter is summed over the whole norm-one
group, so replacing the inverse generator parameter in Lemma 4.1 does
not alter the sum. -/
def traceCandidate (g : GU3 q) : ℚ :=
  -((q + 1 : ℕ) : ℚ)⁻¹ * ∑ z : normOne q, (-(q : ℚ)) ^ eigenDimension q g z

theorem traceCandidate_conjugate (h g : GU3 q) :
    traceCandidate q (h * g * h⁻¹) = traceCandidate q g := by
  simp only [traceCandidate, eigenDimension_conjugate]

/-- The desired degree is computed on the actual identity matrix. -/
theorem traceCandidate_one : traceCandidate q 1 = (q : ℚ) * (q - 1) := by
  have hcard : Fintype.card (normOne q) = q + 1 := by
    simpa only [Nat.card_eq_fintype_card] using normOne_card q
  have hs : (∑ z : normOne q, (-(q : ℚ)) ^ eigenDimension q 1 z) =
      (q + 1 : ℕ) + ((-(q : ℚ)) ^ 3 - 1) := by
    calc
      _ = ∑ z : normOne q, (1 + if z = 1 then (-(q : ℚ)) ^ 3 - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [eigenDimension_one]
        by_cases hz : z = 1 <;> simp [hz]
      _ = _ := by simp [Finset.sum_add_distrib, hcard]
  rw [traceCandidate, hs]
  have hq : ((q + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

def complexTraceCandidate (g : GU3 q) : ℂ := traceCandidate q g

theorem complexTraceCandidate_rational (g : GU3 q) :
    ∃ r : ℚ, complexTraceCandidate q g = (r : ℂ) := ⟨traceCandidate q g, rfl⟩

end Feit.ConductorWidthUnitary
