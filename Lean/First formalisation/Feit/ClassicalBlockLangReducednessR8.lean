import Feit.ConcreteSpecialLinearLangInputR8
import Feit.SpecialLinearStrictSchematicImageR8
import Feit.SpecialLinearPolynomialPeriodR8
import Feit.ClassicalBlockRationalDLInterfaceR7

/-! Reducedness of the SAME canonical original block Lang scheme.
The sole external reducedness clause is the root-registered finite-field
wrapper. The positive exponent, actual strict schematic-image equality,
and positive scheme-endomorphism iterate are all discharged here.
No action, cohomological comparison or arbitrary target is an input.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Feit.ClassicalBlockLangReducednessR8
open ClassicalBlockRationalDLInterfaceR7

 theorem frobeniusExponent_pos (F : Type) [Field F] [Finite F]
    (p f : ℕ) (hq : Nat.card F=p^f) : 0 < f := by
  have hc : 1 < Nat.card F := Finite.one_lt_card
  by_contra hf
  have hz : f=0 := Nat.eq_zero_of_not_pos hf
  rw [hz,pow_zero] at hq
  omega

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (D : BlockDatum F L)

theorem isReduced (p : ℕ) [Fact p.Prime] [CharP L p]
    (f : ℕ) (hq : Nat.card F=p^f)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
    (hCE : ConcreteSpecialLinearLangInputR8.Statement F L (Fin D.n)) :
    IsReduced (SpecialLinearLangGeometryR8.geometry L (Fin D.n) p
      D.weight f D.graph D.permutation ⟨0,D.positive⟩ hQuotient hOrbit).obj.left := by
  have hf := frobeniusExponent_pos F p f hq
  obtain ⟨m,hm,ht,hperiod⟩ := SpecialLinearPolynomialPeriodR8.exists_positive_power
    L (Fin D.n) p f hf D.graph D.permutation
  have himage := SpecialLinearStrictSchematicImageR8.ambient_kernel_eq
    L (Fin D.n) p D.weight f D.graph D.permutation
  exact hCE (inferInstance : Finite F) (inferInstance : Algebra F L)
    (inferInstance : Algebra.IsAlgebraic F L)
    (inferInstance : IsAlgClosed L) p (Fact.out : p.Prime) (inferInstance : CharP L p)
    D.weight f D.graph D.permutation ⟨0,D.positive⟩ hf hQuotient hOrbit
    himage m (f*m) hm ht hperiod

end Feit.ClassicalBlockLangReducednessR8
