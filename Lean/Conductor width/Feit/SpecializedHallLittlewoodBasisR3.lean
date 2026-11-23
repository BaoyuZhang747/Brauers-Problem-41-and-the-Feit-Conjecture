import Feit.HallLittlewoodIntegralBasisInputR3
import Feit.SymmetricMonomialOrbitCoordinatesR3
import Feit.FiniteFunctionBasisBaseChangeR3

/-! Genuine coefficientwise specialization of the actual integral
Hall--Littlewood basis. Symmetric monomial-orbit coordinates identify the
source and target with finite free function modules; the two inverse basis
matrices are then evaluated entrywise. No specialized-basis assertion, map
from a fraction field, or preservation under an arbitrary linear map is
assumed. Rational parameters include (Q^e)^(-1) with either sign of Q. -/

noncomputable section
open scoped BigOperators
namespace Feit.SpecializedHallLittlewoodBasisR3
open MvPolynomial FiniteHomogeneousSymmetricR3 HallLittlewoodFractionR3
open SymmetricMonomialOrbitCoordinatesR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    {S : Type*} [CommRing S] (f : Coeff →+* S)

def polynomial {n d : ℕ} (μ : Shapes n d) : MvPolynomial (Fin n) S :=
  MvPolynomial.map f (HallLittlewoodIntegralBasisInputR3.polynomial h μ)

def vector {n d : ℕ} (μ : Shapes n d) : space S n d :=
  mapCoefficients Coeff f (HallLittlewoodIntegralBasisInputR3.vector h μ)

@[simp] theorem vector_val {n d : ℕ} (μ : Shapes n d) :
    (vector h f μ).val = polynomial h f μ := rfl

def basis (n d : ℕ) : Module.Basis (Shapes n d) S (space S n d) :=
  (FiniteFunctionBasisBaseChangeR3.basis f
    ((HallLittlewoodIntegralBasisInputR3.basis h hb n d).map
      (coordinateEquiv Coeff n d))).map (coordinateEquiv S n d).symm

@[simp] theorem basis_apply {n d : ℕ} (μ : Shapes n d) :
    basis h hb f n d μ = vector h f μ := by
  apply (coordinateEquiv S n d).injective
  rw [basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [FiniteFunctionBasisBaseChangeR3.basis_vector]
  rw [Module.Basis.map_apply, HallLittlewoodIntegralBasisInputR3.basis_apply]
  exact (coordinateEquiv_map Coeff f (HallLittlewoodIntegralBasisInputR3.vector h μ)).symm

@[simp] theorem coe_basis (n d : ℕ) :
    (basis h hb f n d : Shapes n d → space S n d) = vector h f :=
  funext (basis_apply h hb f)

include hb in
theorem linearIndependent (n d : ℕ) :
    LinearIndependent S (vector h f (n:=n) (d:=d)) := by
  simpa only [coe_basis] using (basis h hb f n d).linearIndependent

include hb in
theorem span_eq_top (n d : ℕ) :
    Submodule.span S (Set.range (vector h f (n:=n) (d:=d))) = ⊤ := by
  simpa only [coe_basis] using (basis h hb f n d).span_eq

def coefficients {n d : ℕ} (p : space S n d) : Shapes n d →₀ S :=
  (basis h hb f n d).repr p

theorem expansion {n d : ℕ} (p : space S n d) :
    ∑ μ : Shapes n d, C (coefficients h hb f p μ) * polynomial h f μ = p.val := by
  have he := congrArg (fun p : space S n d => p.val) ((basis h hb f n d).sum_repr p)
  simpa [coefficients, MvPolynomial.smul_eq_C_mul] using he

theorem coefficients_map {n d : ℕ} (p : space Coeff n d) (μ : Shapes n d) :
    coefficients h hb f (mapCoefficients Coeff f p) μ =
      f ((HallLittlewoodIntegralBasisInputR3.basis h hb n d).repr p μ) := by
  change ((FiniteFunctionBasisBaseChangeR3.basis f
    ((HallLittlewoodIntegralBasisInputR3.basis h hb n d).map
      (coordinateEquiv Coeff n d))).map (coordinateEquiv S n d).symm).repr
        (mapCoefficients Coeff f p) μ = _
  rw [Module.Basis.map_repr]
  change (FiniteFunctionBasisBaseChangeR3.basis f
    ((HallLittlewoodIntegralBasisInputR3.basis h hb n d).map
      (coordinateEquiv Coeff n d))).repr
        (coordinateEquiv S n d (mapCoefficients Coeff f p)) μ = _
  rw [coordinateEquiv_map, FiniteFunctionBasisBaseChangeR3.basis_repr_map]
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem schur_coefficients {n d : ℕ} (ν μ : Shapes n d) :
    coefficients h hb f (FiniteSchurHomogeneityR3.schurVector S n d ν) μ =
      f (HallLittlewoodIntegralBasisInputR3.schurCoefficient h hb ν μ) := by
  have hp : mapCoefficients Coeff f (FiniteSchurHomogeneityR3.schurVector Coeff n d ν) =
      FiniteSchurHomogeneityR3.schurVector S n d ν := by
    apply Subtype.ext
    exact FiniteJacobiTrudiR3.map_jacobiTrudi (Fin n) Coeff f (rows ν)
  rw [← hp]
  exact coefficients_map h hb f _ μ

/-- Literal evaluation of the integral parameter, coefficient by coefficient. -/
def parameterEvaluation (t : ℚ) : Coeff →+* ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℚ) t

@[simp] theorem parameterEvaluation_X (t : ℚ) : parameterEvaluation t Polynomial.X = t := by
  simp [parameterEvaluation]

def rationalBasis (t : ℚ) (n d : ℕ) : Module.Basis (Shapes n d) ℚ (space ℚ n d) :=
  basis h hb (parameterEvaluation t) n d

@[simp] theorem rationalBasis_apply (t : ℚ) {n d : ℕ} (μ : Shapes n d) :
    (rationalBasis h hb t n d μ).val =
      MvPolynomial.map (parameterEvaluation t)
        (HallLittlewoodIntegralBasisInputR3.polynomial h μ) := by
  rw [rationalBasis, basis_apply]
  rfl

/-- The precise local parameter in the finite GL/GU alphabets. A nonzero
condition on Q is unnecessary for this basis theorem itself. -/
def orbitBasis (Q : ℚ) (e n d : ℕ) : Module.Basis (Shapes n d) ℚ (space ℚ n d) :=
  rationalBasis h hb (Q ^ e)⁻¹ n d

@[simp] theorem orbitBasis_apply (Q : ℚ) (e : ℕ) {n d : ℕ} (μ : Shapes n d) :
    (orbitBasis h hb Q e n d μ).val =
      MvPolynomial.map (parameterEvaluation (Q ^ e)⁻¹)
        (HallLittlewoodIntegralBasisInputR3.polynomial h μ) :=
  rationalBasis_apply h hb (Q ^ e)⁻¹ μ

end Feit.SpecializedHallLittlewoodBasisR3
