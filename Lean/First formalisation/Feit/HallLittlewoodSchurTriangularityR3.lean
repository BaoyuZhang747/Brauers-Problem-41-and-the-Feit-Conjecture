import Feit.HallLittlewoodIntegralBasisInputR3
import Feit.FiniteShapeDominanceR3
import Feit.TriangularBasisChangeR3

/-! The exact universal polynomial triangularity statement of Macdonald,
Symmetric Functions and Hall Polynomials (2nd ed., 1995), III.2 (2.6),
printed p209: P_nu - s_nu is an integral combination of strictly dominated
Schur polynomials. The statement below concerns the uniquely specified literal
Hall--Littlewood polynomials and actual Jacobi--Trudi determinants. No inhabitant
is postulated. Actual inverse basis coordinates are then proved unitriangular.
Specialization is ordinary evaluation of these integral coefficient polynomials;
neither a specialized basis nor a character comparison is asserted here.
-/
noncomputable section
namespace Feit.HallLittlewoodSchurTriangularityR3
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3
open FiniteShapeDominanceR3 TriangularBasisChangeR3

/-- Universal published triangularity for the actual finite polynomial formula.
It supplies no Kostka coefficient, diagonal, staircase or character conclusion. -/
def SchurTriangularityInput (h : NormalizationDivisibilityInput) : Prop :=
  ∀ (n d : ℕ) (ν : Shapes n d),
    vector h ν - schurVector Coeff n d ν ∈
      lowerSpan (R:=Coeff) StrictDominance (schurVector Coeff n d) ν

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
variable (ht : SchurTriangularityInput h) {n d : ℕ}
include ht

theorem schur_lower_span (ν : Shapes n d) :
    schurVector Coeff n d ν - basis h hb n d ν ∈
      lowerSpan (R:=Coeff) StrictDominance (basis h hb n d) ν := by
  apply inverse_lower_span StrictDominance strictDominance_wellFounded
    (fun h₁ h₂ => strictDominance_trans h₁ h₂) (schurVector Coeff n d) (basis h hb n d)
  intro μ
  simpa only [basis_apply] using ht n d μ

theorem schurCoefficient_self (ν : Shapes n d) :
    schurCoefficient h hb ν ν = 1 := by
  classical
  change (basis h hb n d).repr (schurVector Coeff n d ν) ν = 1
  have hx := schur_lower_span (h:=h) (hb:=hb) (ht:=ht) ν
  generalize he : basis h hb n d = b at hx ⊢
  have hs := b.repr_support_subset_of_mem_span {j | StrictDominance j ν} hx
  have hn : ν ∉ (b.repr (schurVector Coeff n d ν - b ν)).support :=
    fun hmem => strictDominance_irrefl ν (hs hmem)
  have hz := Finsupp.notMem_support_iff.mp hn
  have hm := map_sub b.repr (schurVector Coeff n d ν) (b ν)
  rw [hm] at hz
  have heq : b.repr (schurVector Coeff n d ν) ν - 1 = 0 := by
    simpa [map_sub, b.repr_self, Finsupp.single_apply] using hz
  exact sub_eq_zero.mp heq

theorem schurCoefficient_eq_zero (ν μ : Shapes n d) (hdom : ¬ Dominates ν μ) :
    schurCoefficient h hb ν μ = 0 := by
  change (basis h hb n d).repr (schurVector Coeff n d ν) μ = 0
  have hx := schur_lower_span (h:=h) (hb:=hb) (ht:=ht) ν
  generalize he : basis h hb n d = b at hx ⊢
  apply coordinate_zero_of_lower_span (R:=Coeff) (M:=space Coeff n d)
    (StrictDominance (n:=n) (d:=d)) b
    (schurVector Coeff n d) (i:=ν) (j:=μ) hx
  · exact fun hs => hdom hs.1
  · intro he
    subst μ
    exact hdom (dominates_refl ν)

theorem dominates_of_schurCoefficient_ne_zero (ν μ : Shapes n d)
    (hn : schurCoefficient h hb ν μ ≠ 0) : Dominates ν μ := by
  by_contra hd
  exact hn (schurCoefficient_eq_zero h hb ht ν μ hd)

omit ht
/-- The actual finite Schur-to-Hall--Littlewood coordinate matrix. -/
def transitionMatrix (n d : ℕ) : Matrix (Shapes n d) (Shapes n d) Coeff :=
  schurCoefficient h hb

include ht
theorem transitionMatrix_unitriangular (n d : ℕ) :
    (∀ ν, transitionMatrix h hb n d ν ν = 1) ∧
    (∀ ν μ, ¬ Dominates ν μ → transitionMatrix h hb n d ν μ = 0) :=
  ⟨schurCoefficient_self h hb ht, schurCoefficient_eq_zero h hb ht⟩

variable {S : Type*} [CommRing S]

omit ht
/-- Genuine evaluation of the integral coefficient polynomial, valid at every
parameter, including zero and negative parameters. -/
def evaluatedCoefficient (q : S) (ν μ : Shapes n d) : S :=
  Polynomial.eval₂RingHom (Int.castRingHom S) q (schurCoefficient h hb ν μ)

include ht
@[simp] theorem evaluatedCoefficient_self (q : S) (ν : Shapes n d) :
    evaluatedCoefficient h hb q ν ν = 1 := by
  simp only [evaluatedCoefficient, schurCoefficient_self h hb ht, map_one]

theorem evaluatedCoefficient_eq_zero (q : S) (ν μ : Shapes n d)
    (hdom : ¬ Dominates ν μ) : evaluatedCoefficient h hb q ν μ = 0 := by
  simp only [evaluatedCoefficient, schurCoefficient_eq_zero h hb ht ν μ hdom, map_zero]

theorem positive_negative_diagonal (q : S) (ν : Shapes n d) :
    evaluatedCoefficient h hb q ν ν = 1 ∧
      evaluatedCoefficient h hb (-q) ν ν = 1 :=
  ⟨evaluatedCoefficient_self h hb ht q ν, evaluatedCoefficient_self h hb ht (-q) ν⟩

/-- The equal-statistic sign cancellation used after an actual self-transpose
label has been identified. No label or statistic identification is assumed here. -/
theorem signed_diagonal (q : S) (ν : Shapes n d) (a : ℕ) :
    (-1 : S) ^ (a + a) * evaluatedCoefficient h hb (-q) ν ν = 1 := by
  rw [evaluatedCoefficient_self h hb ht]
  simp [pow_add, ← mul_pow]

end Feit.HallLittlewoodSchurTriangularityR3
