import Feit.MultialphabetSymmetricCoordinatesR3
import Feit.MultialphabetHomogeneousProductR3

/-! Exact reconstruction of a single multidegree block and literal products
of separately symmetric homogeneous polynomials. This identifies the actual
polynomial product with its finite monomial-orbit coordinate vector. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetSymmetricProductR3
open MvPolynomial FiniteHomogeneousSymmetricR3 MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
    (R : Type*) [CommSemiring R] (w : O → ℕ) (n N : ℕ)

local instance : DecidableEq (Patterns w N) := Classical.decEq _

theorem reconstruct_single (k : Patterns w N)
    (c : (∀ o, SymmetricMonomialOrbitCoordinatesR3.Orbit n (k.val o).val) → R) :
    reconstruct R w n N (Pi.single k c) =
      ∑ a : ∀ o, Exponents n (k.val o).val,
        monomial (flatten w n N ⟨k,a⟩).val
          (c (fun o => SymmetricMonomialOrbitCoordinatesR3.orbit (a o))) := by
  classical
  change (∑ a : (Σ j : Patterns w N, ∀ o, Exponents n (j.val o).val),
    monomial (flatten w n N a).val
      ((Pi.single k c : OrbitCoordinates R w n N) a.1
        (fun o => SymmetricMonomialOrbitCoordinatesR3.orbit (a.2 o)))) = _
  have hs := Fintype.sum_sigma (fun a : (Σ j : Patterns w N, ∀ o, Exponents n (j.val o).val) =>
    monomial (flatten w n N a).val
      ((Pi.single k c : OrbitCoordinates R w n N) a.1
        (fun o => SymmetricMonomialOrbitCoordinatesR3.orbit (a.2 o))))
  refine hs.trans ?_
  rw [Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro a _
    rw [Pi.single_eq_of_ne hj]
    exact map_zero _
  · simp

def productCoordinates (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val) :
    (∀ o, SymmetricMonomialOrbitCoordinatesR3.Orbit n (k.val o).val) → R :=
  fun a => ∏ o, SymmetricMonomialOrbitCoordinatesR3.coordinateEquiv R n _ (p o) (a o)

theorem reconstruct_single_product (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val) :
    reconstruct R w n N (Pi.single k (productCoordinates R w n N k p)) =
      MultialphabetHomogeneousProductR3.product n (fun o => (p o).val) := by
  rw [reconstruct_single,
    MultialphabetHomogeneousProductR3.product_expansion n (fun o => (k.val o).val)
      (fun o => (p o).val) (fun o => (p o).property.1)]
  apply Finset.sum_congr rfl
  intro a _
  rfl

/-- The literal polynomial product belongs to the actual weighted symmetric
space, with its degree and symmetry derived by exact reconstruction. -/
def vector (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val) :
    MultialphabetSymmetricCoordinatesR3.space R w n N :=
  reconstructionVector R w n N (Pi.single k (productCoordinates R w n N k p))

@[simp] theorem vector_val (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val) :
    (vector R w n N k p).val =
      ∏ o, rename (fun j => (o,j)) (p o).val :=
  reconstruct_single_product R w n N k p

theorem coordinates_vector (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val) :
    coordinateMap R w n N (vector R w n N k p) =
      Pi.single k (productCoordinates R w n N k p) :=
  coordinates_reconstruction R w n N _

theorem coordinateEquiv_symm_single_product (hw : ∀ o, 0 < w o) (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val) :
    (coordinateEquiv R w n N hw).symm
        (Pi.single k (productCoordinates R w n N k p)) = vector R w n N k p := by
  apply (coordinateEquiv R w n N hw).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (coordinates_vector R w n N k p).symm

end Feit.MultialphabetSymmetricProductR3
