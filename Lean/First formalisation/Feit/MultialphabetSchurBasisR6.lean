import Feit.FiniteSchurTransposeR6
import Feit.MultialphabetSymmetricProductR3
import Feit.FiniteProductFunctionBasisR3
import Mathlib.LinearAlgebra.StdBasis

/-! Construct the genuine Schur basis of the actual weighted separately
symmetric polynomial space from the previously derived finite Schur bases.
Its vectors are literal products in disjoint alphabets, and its coordinates
on an actual product are the products of the local Schur coordinates.
No tensor factorization or branching formula is supplied as a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetSchurBasisR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3
open FiniteSchurTransposeR6 MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetSymmetricProductR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (R : Type*) [Field R] (w : O → ℕ) (n N : ℕ)

abbrev Index := Σ k : Patterns w N, ∀o, Shapes n (k.val o).val

def localBasis (k : Patterns w N) (o : O) :
    Module.Basis (Shapes n (k.val o).val) R
      (SymmetricMonomialOrbitCoordinatesR3.Orbit n (k.val o).val → R) :=
  (schurBasis h hb ht R n _).map
    (SymmetricMonomialOrbitCoordinatesR3.coordinateEquiv R n _)

def blockBasis (k : Patterns w N) :
    Module.Basis (∀o, Shapes n (k.val o).val) R
      ((∀o, SymmetricMonomialOrbitCoordinatesR3.Orbit n (k.val o).val) → R) :=
  FiniteProductFunctionBasisR3.basis (localBasis h hb ht R w n N k)

theorem blockBasis_vector (k : Patterns w N) (i : ∀o, Shapes n (k.val o).val) :
    blockBasis h hb ht R w n N k i =
      productCoordinates R w n N k (fun o => schurVector R n _ (i o)) := by
  funext a
  simp only [blockBasis, FiniteProductFunctionBasisR3.basis_apply,
    localBasis, Module.Basis.map_apply, schurBasis_apply, productCoordinates]

def basis (hw : ∀o, 0<w o) :
    Module.Basis (Index w n N) R (MultialphabetSymmetricCoordinatesR3.space R w n N) :=
  (Pi.basis (blockBasis h hb ht R w n N)).map
    (MultialphabetSymmetricCoordinatesR3.coordinateEquiv R w n N hw).symm

@[simp] theorem basis_apply (hw : ∀o, 0<w o) (i : Index w n N) :
    basis h hb ht R w n N hw i =
      vector R w n N i.1 (fun o => schurVector R n _ (i.2 o)) := by
  rw [basis, Module.Basis.map_apply, Pi.basis_apply, blockBasis_vector]
  exact coordinateEquiv_symm_single_product R w n N hw _ _

@[simp] theorem basis_val (hw : ∀o, 0<w o) (i : Index w n N) :
    (basis h hb ht R w n N hw i).val =
      ∏o, rename (fun j => (o,j))
        (FiniteJacobiTrudiR3.jacobiTrudi (Fin n) R (rows (i.2 o))) := by
  rw [basis_apply, vector_val]
  rfl

theorem basis_repr_product (hw : ∀o, 0<w o) (k : Patterns w N)
    (p : ∀o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val)
    (i : ∀o, Shapes n (k.val o).val) :
    (basis h hb ht R w n N hw).repr (vector R w n N k p) ⟨k,i⟩ =
      ∏o, (schurBasis h hb ht R n _).repr (p o) (i o) := by
  unfold basis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]
  change (blockBasis h hb ht R w n N k).repr
    (coordinateMap R w n N (vector R w n N k p) k) i = _
  rw [coordinates_vector]
  simp only [Pi.single_eq_same]
  rw [blockBasis]
  change (FiniteProductFunctionBasisR3.basis (localBasis h hb ht R w n N k)).repr
    (fun a => ∏o, SymmetricMonomialOrbitCoordinatesR3.coordinateEquiv R n _ (p o) (a o)) i = _
  rw [FiniteProductFunctionBasisR3.basis_repr_product]
  apply Finset.prod_congr rfl
  intro o _
  simp only [localBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

theorem basis_repr_product_off (hw : ∀o, 0<w o) (k : Patterns w N)
    (p : ∀o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val)
    (i : Index w n N) (hi : i.1≠k) :
    (basis h hb ht R w n N hw).repr (vector R w n N k p) i = 0 := by
  unfold basis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]
  change (blockBasis h hb ht R w n N i.1).repr
    (coordinateMap R w n N (vector R w n N k p) i.1) i.2 = 0
  rw [coordinates_vector, Pi.single_eq_of_ne hi]
  simp

end Feit.MultialphabetSchurBasisR6
