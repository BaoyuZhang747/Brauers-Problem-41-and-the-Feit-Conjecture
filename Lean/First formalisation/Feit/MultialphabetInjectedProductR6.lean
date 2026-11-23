import Feit.MultialphabetPatternProjectionR6
import Feit.MultialphabetSparseProductR6

/-! Literal products on an injected finite alphabet family, at any allowed
degree allocation.  The full pattern and its constant-one inactive factors
are constructed.  Exact pattern selection is proved on the actual product.
No target Green coordinate or character conclusion is a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetInjectedProductR6
open MultialphabetExponentCoordinatesR3 MultialphabetSymmetricCoordinatesR3
open MultialphabetSymmetricProductR3 SupportedSingleAlphabetR6

variable {O B : Type*} [Fintype O] [DecidableEq O] [Fintype B]
  (w : O → ℕ) (n N : ℕ) (j : B → O) (hj : Function.Injective j)
  (d : B → ℕ) (hd : ∀ b, d b ≤ N)
  (ht : (∑ b, w (j b)*d b) = N)

def values (o : O) : Fin (N+1) :=
  if he : ∃ b, j b = o then ⟨d (Classical.choose he), Nat.lt_succ_of_le (hd _)⟩ else 0

include hj in
omit [Fintype O] in
theorem values_at (b : B) : (values N j d hd (j b)).val = d b := by
  have he : ∃ a, j a = j b := ⟨b,rfl⟩
  simp only [values, dif_pos he]
  rw [hj (Classical.choose_spec he)]

omit [Fintype O] in
theorem values_off (o : O) (ho : o ∉ Set.range j) : (values N j d hd o).val = 0 := by
  have he : ¬ ∃ b, j b = o := ho
  simp only [values, dif_neg he, Fin.val_zero]

include hj ht in
theorem values_total : (∑ o, w o*(values N j d hd o).val) = N := by
  calc
    _ = ∑ b, w (j b)*d b := by
      symm
      apply Fintype.sum_of_injective j hj
      · intro o ho
        rw [values_off N j d hd o ho, mul_zero]
      · intro b
        rw [values_at N j hj d hd b]
    _ = N := ht

def pattern : Patterns w N :=
  ⟨values N j d hd, values_total w N j hj d hd ht⟩

variable (R : Type*) [CommRing R]
  (P : ∀ b, FiniteHomogeneousSymmetricR3.space R n (d b))

def factors (o : O) : FiniteHomogeneousSymmetricR3.space R n
    ((pattern w N j hj d hd ht).val o).val :=
  if he : ∃ b, j b = o then
    castSpace n ((values_at N j hj d hd (Classical.choose he)).symm.trans
      (congrArg (fun z => (values N j d hd z).val) (Classical.choose_spec he)))
      (P (Classical.choose he))
  else castSpace n (values_off N j d hd o he).symm (HallLittlewoodDegreeZeroR6.oneVector R n)

def product : MultialphabetSymmetricCoordinatesR3.space R w n N :=
  vector R w n N (pattern w N j hj d hd ht) (factors w n N j hj d hd ht R P)

theorem product_val :
    (product w n N j hj d hd ht R P).val =
      ∏ b, MvPolynomial.rename (fun i => (j b,i)) (P b).val := by
  rw [product, vector_val]
  symm
  apply Fintype.prod_of_injective j hj
  · intro o ho
    have he : ¬ ∃ b, j b = o := ho
    simp only [factors, dif_neg he, castSpace_val, HallLittlewoodDegreeZeroR6.oneVector_val, map_one]
  · intro b
    have he : ∃ a, j a = j b := ⟨b,rfl⟩
    simp only [factors, dif_pos he, castSpace_val]
    rw [hj (Classical.choose_spec he)]

theorem select_product (hw : ∀ o, 0 < w o) (k : Patterns w N) :
    MultialphabetPatternProjectionR6.select R w n N k (product w n N j hj d hd ht R P) =
      if pattern w N j hj d hd ht = k then product w n N j hj d hd ht R P else 0 := by
  apply coordinateMap_injective R w n N hw
  rw [MultialphabetPatternProjectionR6.coordinates_select]
  simp only [product, coordinates_vector]
  split_ifs with he
  · subst k
    funext l a
    by_cases hl : l = pattern w N j hj d hd ht
    · subst l
      simp [coordinates_vector]
    · simp [hl, coordinates_vector]
  · rw [map_zero]
    funext l a
    by_cases hl : l = k
    · subst l
      simp [Ne.symm he]
    · simp [hl]

end Feit.MultialphabetInjectedProductR6
