import Feit.MultialphabetSchurBasisR6
import Feit.MultialphabetSymmetricBaseChangeR3

/-! Literal coefficient extension for the constructed weighted Schur basis.
The basis polynomials map by Jacobi--Trudi, and finite basis expansion then
proves the coordinate equality. No comparison is an additional input. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.MultialphabetSchurBaseChangeR6
open MvPolynomial MultialphabetSchurBasisR6 MultialphabetSymmetricBaseChangeR3
open MultialphabetSymmetricCoordinatesR3
variable {O A B : Type*} [Fintype O] [DecidableEq O] [Field A] [Field B]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (f : A →+* B) (w : O → ℕ) (n N : ℕ) (hw : ∀o,0<w o)

theorem map_basis (i : Index w n N) :
    mapCoefficients f (basis h hb ht A w n N hw i)=basis h hb ht B w n N hw i := by
  apply Subtype.ext
  simp only [mapCoefficients_val,basis_val,map_prod,map_rename,
    FiniteJacobiTrudiR3.map_jacobiTrudi]

theorem mapped_expansion (p : space A w n N) :
    ∑i : Index w n N, f ((basis h hb ht A w n N hw).repr p i) •
      basis h hb ht B w n N hw i=mapCoefficients f p := by
  have he := congrArg (mapCoefficients f) ((basis h hb ht A w n N hw).sum_repr p)
  simpa only [mapCoefficients_sum,mapCoefficients_smul,map_basis] using he

theorem coefficients_map (p : space A w n N) (i : Index w n N) :
    (basis h hb ht B w n N hw).repr (mapCoefficients f p) i=
      f ((basis h hb ht A w n N hw).repr p i) := by
  rw [← mapped_expansion h hb ht f w n N hw p]
  exact congrFun ((basis h hb ht B w n N hw).repr_sum_self _) i
end Feit.MultialphabetSchurBaseChangeR6
