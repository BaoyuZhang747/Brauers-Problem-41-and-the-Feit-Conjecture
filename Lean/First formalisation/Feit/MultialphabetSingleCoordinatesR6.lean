import Feit.MultialphabetProductCoordinatesR6
import Feit.MultialphabetSupportProjectionR6
import Feit.HallLittlewoodDegreeZeroR6

/-! A literal single-alphabet polynomial has the selected local HL
coordinate in the constructed multialphabet basis. All other factors are
proved equal to one from their zero degrees, using the explicit published
zero-adjoining input. No product or coordinate comparison is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.MultialphabetSingleCoordinatesR6
open MultialphabetHallLittlewoodBasisR3 MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricProductR3 MultialphabetSupportProjectionR6
open HallLittlewoodAlphabetStabilityR6 FiniteHomogeneousSymmetricR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (R : Type*) [CommRing R] (f : O → HallLittlewoodFractionR3.Coeff →+* R)
  (w : O → ℕ) (n N : ℕ) (hw : ∀ o, 0 < w o)
  (i : Index w n N) (o₀ : O)
  (p : FiniteHomogeneousSymmetricR3.space R n (i.1.val o₀).val)

def factors : ∀ o, FiniteHomogeneousSymmetricR3.space R n (i.1.val o).val :=
  fun o => if he : o = o₀ then he.symm ▸ p
    else SpecializedHallLittlewoodBasisR3.basis h hb (f o) n _ (i.2 o)

@[simp] theorem factors_self : factors h hb R f w n N i o₀ p o₀ = p := by
  simp [factors]

theorem factors_other (o : O) (ho : o ≠ o₀) :
    factors h hb R f w n N i o₀ p o =
      SpecializedHallLittlewoodBasisR3.basis h hb (f o) n _ (i.2 o) := by
  simp only [factors, dif_neg ho]

theorem product_coordinate :
    (basis h hb R f w n N hw).repr
      (vector R w n N i.1 (factors h hb R f w n N i o₀ p)) i =
      (SpecializedHallLittlewoodBasisR3.basis h hb (f o₀) n _).repr p (i.2 o₀) := by
  rw [MultialphabetProductCoordinatesR6.basis_repr_product]
  rw [Finset.prod_eq_single o₀]
  · rw [factors_self]
  · intro o _ ho
    rw [factors_other h hb R f w n N i o₀ p o ho]
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same]
  · simp

variable (hs : ZeroAdjoiningInput h) (hi : supportedPattern w N {o₀} i.1)

include hs hi in
theorem product_val :
    (vector R w n N i.1 (factors h hb R f w n N i o₀ p)).val =
      MvPolynomial.rename (fun j => (o₀,j)) p.val := by
  rw [vector_val, Finset.prod_eq_single o₀]
  · rw [factors_self]
  · intro o _ ho
    rw [factors_other h hb R f w n N i o₀ p o ho]
    have hz : (i.1.val o).val = 0 := hi o (by simpa only [Finset.mem_singleton] using ho)
    have hzero : ∀ {d : ℕ} (mu : Shapes n d), d = 0 →
        (SpecializedHallLittlewoodBasisR3.basis h hb (f o) n d mu).val = 1 := by
      intro d mu hd
      subst d
      exact HallLittlewoodDegreeZeroR6.specialized_basis_val_degree_zero h hs (f o) hb mu
    rw [hzero (i.2 o) hz, map_one]
  · simp

def singleVector : MultialphabetSymmetricCoordinatesR3.space R w n N :=
  ⟨MvPolynomial.rename (fun j => (o₀,j)) p.val, by
    rw [← product_val h hb R f w n N i o₀ p hs hi]
    exact (vector R w n N i.1 (factors h hb R f w n N i o₀ p)).property⟩

theorem singleVector_eq_product :
    singleVector h hb R f w n N i o₀ p hs hi =
      vector R w n N i.1 (factors h hb R f w n N i o₀ p) :=
  Subtype.ext (product_val h hb R f w n N i o₀ p hs hi).symm

theorem single_coordinate :
    (basis h hb R f w n N hw).repr (singleVector h hb R f w n N i o₀ p hs hi) i =
      (SpecializedHallLittlewoodBasisR3.basis h hb (f o₀) n _).repr p (i.2 o₀) := by
  rw [singleVector_eq_product, product_coordinate]

variable (g : ℚ →+* R) (Q : ℚ) (hQ : Q ≠ 0)

omit f in
theorem normalized_single_coordinate :
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb g w n N hw Q hQ).repr
      (singleVector h hb R
        (fun o => g.comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q^w o)⁻¹))
        w n N i o₀ p hs hi) i =
      g (Q ^ CharacteristicBasisNormalizationR3.weightedStatistic w
        (MultialphabetNormalizedBaseChangeR3.labels w n N i)) *
        (SpecializedHallLittlewoodBasisR3.basis h hb
          (g.comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q^w o₀)⁻¹)) n _).repr
          p (i.2 o₀) := by
  rw [MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr]
  unfold MultialphabetNormalizedBaseChangeR3.orbitBasis
  rw [single_coordinate]

end Feit.MultialphabetSingleCoordinatesR6
