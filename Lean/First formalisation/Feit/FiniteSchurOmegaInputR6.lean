import Feit.FiniteSchurTransposeR6
import Feit.FiniteNewtonDeterminantR3
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! One narrow published compatibility proposition for the already constructed
degree-wise Schur transpose. Macdonald, second edition, I.2 printed 21--22
defines the stable graded algebra involution; printed 24 gives
omega(p_r)=(-1)^(r-1)p_r; I.3 (3.8), printed 42 gives its Schur transpose action.
The finite projection is an isomorphism only in the stable range d <= n
(I.2, printed 18--19), which is retained explicitly here.

The formal variables are p_1,...,p_d, with weight i+1 on coordinate i : Fin d.
Both evaluations are literal rational polynomials in n variables. The input
mentions only actual homogeneous symmetric vectors with these evaluations;
it supplies neither an arbitrary map nor any Green, Adams-product coefficient,
character, theta-functional, eta, or multiplicity assertion. No inhabitant is
asserted. Degree zero is proved from the constructed map, outside the input. -/

noncomputable section
namespace Feit.FiniteSchurOmegaInputR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteSchurTransposeR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3

/-- Literal evaluation at the first d positive power sums. -/
def powerEvaluation (n d : ℕ) :
    MvPolynomial (Fin d) ℚ →+* MvPolynomial (Fin n) ℚ :=
  eval₂Hom C (fun i => psum (Fin n) ℚ (i.val + 1))

/-- Literal evaluation at the stable omega images of those same generators. -/
def signedPowerEvaluation (n d : ℕ) :
    MvPolynomial (Fin d) ℚ →+* MvPolynomial (Fin n) ℚ :=
  eval₂Hom C (fun i => (-1 : ℚ)^i.val • psum (Fin n) ℚ (i.val + 1))

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h)

/-- The positive-degree rational finite specialization of the published omega
identity, using the proved Schur transpose map and the essential stable bound.
No inhabitant of this proposition is asserted in the formal development. -/
def PowerSumOmegaInput : Prop :=
  ∀ (n d : ℕ) (_hd : 0 < d) (hdn : d ≤ n)
    (P : MvPolynomial (Fin d) ℚ),
    P.IsWeightedHomogeneous (fun i => i.val + 1) d →
    ∀ (p q : space ℚ n d),
      p.val = powerEvaluation n d P →
      q.val = signedPowerEvaluation n d P →
      schurTranspose h hb ht ℚ n d hdn p = q

theorem schurTranspose_degree_zero (n : ℕ) :
    schurTranspose h hb ht ℚ n 0 (Nat.zero_le n) = LinearMap.id := by
  apply (schurBasis h hb ht ℚ n 0).ext
  intro mu
  simp only [schurBasis_apply, schurTranspose_schur, LinearMap.id_apply]
  congr 1
  apply Subtype.ext
  funext i
  apply Fin.ext
  omega

theorem powerEvaluation_degree_zero (n : ℕ) :
    powerEvaluation n 0 = signedPowerEvaluation n 0 := by
  unfold powerEvaluation signedPowerEvaluation
  congr 1
  funext i
  exact Fin.elim0 i

theorem omega_degree_zero (n : ℕ) (P : MvPolynomial (Fin 0) ℚ)
    (p q : space ℚ n 0)
    (hp : p.val = powerEvaluation n 0 P)
    (hq : q.val = signedPowerEvaluation n 0 P) :
    schurTranspose h hb ht ℚ n 0 (Nat.zero_le n) p = q := by
  rw [schurTranspose_degree_zero]
  apply Subtype.ext
  change p.val = q.val
  rw [hp, hq, powerEvaluation_degree_zero]

end Feit.FiniteSchurOmegaInputR6
