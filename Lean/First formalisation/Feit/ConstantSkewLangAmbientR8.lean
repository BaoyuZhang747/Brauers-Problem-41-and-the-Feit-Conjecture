import Feit.SpecialLinearFiniteProductIntegralR8
import Feit.ConstantSkewSpecialLinearLangR8

/-! The actual constant-product Lang geometry with ambient reducedness
proved from the integral SL coordinate rings. This removes only the
ambient reducedness argument: the Lang locus itself is not asserted reduced.
All quotients, the full intersection orbit and the original word are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConstantSkewLangAmbientR8
open AlgebraicHomogeneousQuotientStatementR8 ConstantSkewSpecialLinearLangR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (i₀ : I) (r : ℕ)

include i₀ in
theorem ambient_integral : IsIntegral (∏ᶜ ambientFactors L I r).X.left :=
  SpecialLinearFiniteProductIntegralR8.product_integral L I i₀ (Fin (r+1))

include i₀ in
theorem ambient_reduced : IsReduced (∏ᶜ ambientFactors L I r).X.left :=
  SpecialLinearFiniteProductIntegralR8.product_reduced L I i₀ (Fin (r+1))

variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (w : I → ℤ) (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : Matrix.GeneralLinearGroup I L) (sigma : Aut (ambient L I))
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Q : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ radicalFactors L I w b e r)
    (constantInclusion L I p w k b e Y C0 r))
variable (T : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ imageFactors L I w b e r)
    (imageInclusion L I p w k b e Y C0 r sigma))
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)

def geometry : ClassicalCompactSupportInterfaceR8.Geometry L :=
  ConstantSkewSpecialLinearLangR8.geometry L I p w k b e Y C0 r sigma
    hQuotient Q T (ambient_reduced L I i₀ r) hOrbit

theorem geometry_obj : (geometry L I i₀ r p w k b e Y C0 sigma hQuotient Q T hOrbit).obj=
    ConstantSkewSpecialLinearLangR8.locus L I p w k b e Y C0 r sigma hQuotient Q T := rfl

end Feit.ConstantSkewLangAmbientR8
