import Feit.MultialphabetProductCoordinatesR6
import Feit.SupportedSingleAlphabetR6
import Feit.HallLittlewoodDegreeZeroR6

/-! A literal product on any injected family of actual alphabets is embedded
in the full weighted space by the genuine degree-zero polynomial one off
the image. Its polynomial and basis coordinates are proved to be the
corresponding sparse products. No tensor-coordinate formula is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetSparseProductR6
open FiniteHomogeneousSymmetricR3 MultialphabetHallLittlewoodBasisR3
open MultialphabetSymmetricProductR3 SupportedSingleAlphabetR6

variable {O B : Type*} [Fintype O] [DecidableEq O] [Fintype B]
  (R : Type*) [CommRing R] (w : O → ℕ) (n N : ℕ)
  (i : Index w n N) (j : B → O) (hj : Function.Injective j)
  (d : B → ℕ) (hd : ∀ b, (i.1.val (j b)).val = d b)
  (hz : ∀ o, o ∉ Set.range j → (i.1.val o).val = 0)
  (P : ∀ b, space R n (d b))

def factors (o : O) : space R n (i.1.val o).val :=
  if he : ∃ b, j b = o then
    castSpace n ((hd (Classical.choose he)).symm.trans
      (congrArg (fun z => (i.1.val z).val) (Classical.choose_spec he))) (P (Classical.choose he))
  else castSpace n (hz o he).symm (HallLittlewoodDegreeZeroR6.oneVector R n)

include hj in
theorem factors_at (b : B) :
    factors R w n N i j d hd hz P (j b) = castSpace n (hd b).symm (P b) := by
  apply Subtype.ext
  have he : ∃ b', j b' = j b := ⟨b, rfl⟩
  simp only [factors, dif_pos he, castSpace_val]
  rw [hj (Classical.choose_spec he)]

theorem factors_off (o : O) (ho : o ∉ Set.range j) :
    factors R w n N i j d hd hz P o =
      castSpace n (hz o ho).symm (HallLittlewoodDegreeZeroR6.oneVector R n) := by
  have he : ¬ ∃ b, j b = o := ho
  rw [factors, dif_neg he]

def sparseVector : MultialphabetSymmetricCoordinatesR3.space R w n N :=
  vector R w n N i.1 (factors R w n N i j d hd hz P)

include hj in
theorem sparseVector_val :
    (sparseVector R w n N i j d hd hz P).val =
      ∏ b, MvPolynomial.rename (fun k => (j b,k)) (P b).val := by
  rw [sparseVector, vector_val]
  symm
  apply Fintype.prod_of_injective j hj
  · intro o ho
    rw [factors_off R w n N i j d hd hz P o ho, castSpace_val,
      HallLittlewoodDegreeZeroR6.oneVector_val, map_one]
  · intro b
    rw [factors_at R w n N i j hj d hd hz P b, castSpace_val]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (f : O → HallLittlewoodFractionR3.Coeff →+* R) (hw : ∀ o, 0 < w o)

include hj hs in
theorem basis_repr_sparse :
    (MultialphabetHallLittlewoodBasisR3.basis h hb R f w n N hw).repr
      (sparseVector R w n N i j d hd hz P) i =
      ∏ b, SpecializedHallLittlewoodBasisR3.coefficients h hb (f (j b))
        (P b) (castShape n (hd b) (i.2 (j b))) := by
  rw [sparseVector, MultialphabetProductCoordinatesR6.basis_repr_product]
  symm
  apply Fintype.prod_of_injective j hj
  · intro o ho
    change SpecializedHallLittlewoodBasisR3.coefficients h hb (f o)
      (factors R w n N i j d hd hz P o) (i.2 o) = 1
    rw [factors_off R w n N i j d hd hz P o ho, coefficients_cast]
    exact HallLittlewoodDegreeZeroR6.coefficients_oneVector h hs (f o) hb _
  · intro b
    change _ = SpecializedHallLittlewoodBasisR3.coefficients h hb (f (j b))
      (factors R w n N i j d hd hz P (j b)) (i.2 (j b))
    rw [factors_at R w n N i j hj d hd hz P b, coefficients_cast]

variable (g : ℚ →+* R) (Q : ℚ) (hQ : Q ≠ 0)

include hj hs in
theorem normalized_repr_sparse :
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb g w n N hw Q hQ).repr
      (sparseVector R w n N i j d hd hz P) i =
      g (Q ^ CharacteristicBasisNormalizationR3.weightedStatistic w
        (MultialphabetNormalizedBaseChangeR3.labels w n N i)) *
      ∏ b, SpecializedHallLittlewoodBasisR3.coefficients h hb
        (g.comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w (j b))⁻¹))
        (P b) (castShape n (hd b) (i.2 (j b))) := by
  rw [MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr]
  congr 1
  exact basis_repr_sparse R w n N i j hj d hd hz P h hb hs _ hw

end Feit.MultialphabetSparseProductR6
