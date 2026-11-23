import Feit.MultialphabetSymmetricProductR3
import Feit.SpecializedHallLittlewoodBasisR3
import Feit.FiniteProductFunctionBasisR3
import Mathlib.LinearAlgebra.StdBasis

/-! The genuine Hall--Littlewood basis of the actual weighted separately
symmetric polynomial space. Its indices are literal bounded degree patterns
and one finite shape per alphabet. Coordinate reconstruction identifies every
basis vector with the product of the actual coefficientwise-specialized
Hall--Littlewood polynomials. Only the two original general integral inputs
remain explicit; there is no product-basis or specialization premise. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetHallLittlewoodBasisR3
open MvPolynomial FiniteHomogeneousSymmetricR3 HallLittlewoodFractionR3
open MultialphabetExponentCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (R : Type*) [CommRing R] (f : O → Coeff →+* R)
    (w : O → ℕ) (n N : ℕ)

abbrev Index := Σ k : Patterns w N, ∀ o, Shapes n (k.val o).val

def localBasis (k : Patterns w N) (o : O) :
    Module.Basis (Shapes n (k.val o).val) R
      (SymmetricMonomialOrbitCoordinatesR3.Orbit n (k.val o).val → R) :=
  (SpecializedHallLittlewoodBasisR3.basis h hb (f o) n _).map
    (SymmetricMonomialOrbitCoordinatesR3.coordinateEquiv R n _)

def blockBasis (k : Patterns w N) :
    Module.Basis (∀ o, Shapes n (k.val o).val) R
      ((∀ o, SymmetricMonomialOrbitCoordinatesR3.Orbit n (k.val o).val) → R) :=
  FiniteProductFunctionBasisR3.basis (localBasis h hb R f w n N k)

theorem blockBasis_vector (k : Patterns w N) (i : ∀ o, Shapes n (k.val o).val) :
    blockBasis h hb R f w n N k i =
      MultialphabetSymmetricProductR3.productCoordinates R w n N k
        (fun o => SpecializedHallLittlewoodBasisR3.vector h (f o) (i o)) := by
  funext a
  simp only [blockBasis, FiniteProductFunctionBasisR3.basis_apply,
    localBasis, Module.Basis.map_apply, SpecializedHallLittlewoodBasisR3.basis_apply,
    MultialphabetSymmetricProductR3.productCoordinates]

def basis (hw : ∀ o, 0 < w o) :
    Module.Basis (Index w n N) R (MultialphabetSymmetricCoordinatesR3.space R w n N) :=
  (Pi.basis (blockBasis h hb R f w n N)).map
    (MultialphabetSymmetricCoordinatesR3.coordinateEquiv R w n N hw).symm

@[simp] theorem basis_apply (hw : ∀ o, 0 < w o) (i : Index w n N) :
    basis h hb R f w n N hw i =
      MultialphabetSymmetricProductR3.vector R w n N i.1
        (fun o => SpecializedHallLittlewoodBasisR3.vector h (f o) (i.2 o)) := by
  classical
  rw [basis, Module.Basis.map_apply, Pi.basis_apply, blockBasis_vector]
  exact MultialphabetSymmetricProductR3.coordinateEquiv_symm_single_product R w n N hw _ _

@[simp] theorem basis_val (hw : ∀ o, 0 < w o) (i : Index w n N) :
    (basis h hb R f w n N hw i).val =
      ∏ o, rename (fun j => (o,j))
        (SpecializedHallLittlewoodBasisR3.polynomial h (f o) (i.2 o)) := by
  rw [basis_apply, MultialphabetSymmetricProductR3.vector_val]
  rfl

def polynomial (i : Index w n N) : MvPolynomial (O × Fin n) R :=
  ∏ o, rename (fun j => (o,j))
    (SpecializedHallLittlewoodBasisR3.polynomial h (f o) (i.2 o))

def coefficients (hw : ∀ o, 0 < w o)
    (p : MultialphabetSymmetricCoordinatesR3.space R w n N) : Index w n N →₀ R :=
  (basis h hb R f w n N hw).repr p

theorem expansion (hw : ∀ o, 0 < w o)
    (p : MultialphabetSymmetricCoordinatesR3.space R w n N) :
    ∑ i : Index w n N, C (coefficients h hb R f w n N hw p i) *
      polynomial h R f w n N i = p.val := by
  have he := congrArg (fun p : MultialphabetSymmetricCoordinatesR3.space R w n N => p.val)
    ((basis h hb R f w n N hw).sum_repr p)
  simpa only [coefficients, Submodule.coe_sum, Submodule.coe_smul, basis_val,
    polynomial, MvPolynomial.smul_eq_C_mul] using he

/-- Independent rational evaluations of the actual integral parameter. -/
def rationalBasis (hw : ∀ o, 0 < w o) (t : O → ℚ) :
    Module.Basis (Index w n N) ℚ (MultialphabetSymmetricCoordinatesR3.space ℚ w n N) :=
  basis h hb ℚ (fun o => SpecializedHallLittlewoodBasisR3.parameterEvaluation (t o)) w n N hw

/-- The exact GL/GU local parameter `(Q ^ w(o))⁻¹`, with the sign of Q
retained. The basis construction does not require Q to be nonzero. -/
def orbitBasis (hw : ∀ o, 0 < w o) (Q : ℚ) :
    Module.Basis (Index w n N) ℚ (MultialphabetSymmetricCoordinatesR3.space ℚ w n N) :=
  rationalBasis h hb w n N hw (fun o => (Q ^ w o)⁻¹)

@[simp] theorem orbitBasis_val (hw : ∀ o, 0 < w o) (Q : ℚ) (i : Index w n N) :
    (orbitBasis h hb w n N hw Q i).val =
      ∏ o, rename (fun j => (o,j))
        (MvPolynomial.map (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w o)⁻¹)
          (HallLittlewoodIntegralBasisInputR3.polynomial h (i.2 o))) :=
  basis_val h hb ℚ _ w n N hw i

end Feit.MultialphabetHallLittlewoodBasisR3
