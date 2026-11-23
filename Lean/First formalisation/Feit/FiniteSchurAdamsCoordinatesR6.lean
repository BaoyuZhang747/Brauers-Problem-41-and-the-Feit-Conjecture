import Feit.FiniteSchurMonomialSupportR6
import Feit.HallLittlewoodBoundedCoordinatesR6

/-! The literal Schur Adams product is an actual homogeneous symmetric
vector. Its genuine specialized Hall--Littlewood coordinates vanish outside
the weighted row-sum dominance bound and equal one at that bound. Only the
separately reviewed universal polynomial inputs remain explicit hypotheses.
No eta functional, group multiplicity or desired product coefficient is input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSchurAdamsCoordinatesR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
open FiniteJacobiTrudiR3 FiniteSchurHomogeneityR3 FiniteSchurMonomialSupportR6
open SchurMonomialTriangularityInputR6 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 HallLittlewoodFractionR3

variable {n : ℕ} {R : Type*} [CommRing R]

theorem expand_homogeneous (w k : ℕ) (p : MvPolynomial (Fin n) R)
    (hp : p.IsHomogeneous k) : (MvPolynomial.expand w p).IsHomogeneous (w*k) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp
    ((MvPolynomial.support_expand_subset p) (MvPolynomial.mem_support_iff.mpr hu))
  have hd : v.degree=k := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hv) (hp.coeff_eq_zero hn)
  change (Finsupp.weight (fun _ : Fin n => (1 : ℕ))) (w • v) = w*k
  rw [← Finsupp.degree_eq_weight_one,map_nsmul,hd,smul_eq_mul]

theorem expand_symmetric (w : ℕ) (p : MvPolynomial (Fin n) R) (hp : p.IsSymmetric) :
    (MvPolynomial.expand w p).IsSymmetric := by
  intro e
  rw [MvPolynomial.rename_expand,hp e]

variable (R) {O : Type*} [Fintype O] [DecidableEq O]
  (w k : O → ℕ) (ν : ∀ o, Shapes n (k o))

def productVector : space R n (∑ o, w o*k o) :=
  ⟨∏ o, MvPolynomial.expand (w o) (jacobiTrudi (Fin n) R (rows (ν o))), by
    constructor
    · apply IsHomogeneous.prod
      intro o _
      exact expand_homogeneous (w o) (k o) _
        (by simpa only [sum_rows] using jacobiTrudi_homogeneous (Fin n) R (rows (ν o)))
    · intro e
      simp only [map_prod,MvPolynomial.rename_expand,rename_jacobiTrudi]⟩

@[simp] theorem productVector_val :
    (productVector R w k ν).val =
      ∏ o, MvPolynomial.expand (w o) (jacobiTrudi (Fin n) R (rows (ν o))) := rfl

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
  (f : Coeff →+* R)

include ht hm

theorem coefficient_eq_zero (μ : Shapes n (∑ o, w o*k o))
    (hdom : ¬ Dominates (weightedShape w k ν) μ) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n (∑ o, w o*k o)).repr
      (productVector R w k ν) μ = 0 := by
  apply HallLittlewoodBoundedCoordinatesR6.coefficient_eq_zero R h hb ht hm f
    (productVector R w k ν) (weightedShape w k ν) μ
  · exact schur_adams_full_bounded hm w k ν
  · exact hdom

theorem coefficient_top (hw : ∀ o, w o≠0) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n (∑ o, w o*k o)).repr
      (productVector R w k ν) (weightedShape w k ν) = 1 := by
  rw [HallLittlewoodBoundedCoordinatesR6.coefficient_top R h hb ht hm f
    (productVector R w k ν) (weightedShape w k ν) (schur_adams_full_bounded hm w k ν)]
  exact schur_adams_full_top hm w k hw ν

end Feit.FiniteSchurAdamsCoordinatesR6
