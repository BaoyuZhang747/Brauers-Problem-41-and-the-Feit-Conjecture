import Feit.StandardRegularPrimeSchemeR8
import Feit.SpecialLinearPrimeWordRelationsR8
import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6

/-! The polynomial corrected word with the actual original finite left
matrix commutes with full GL/GU Frobenius as a scheme morphism. Fixedness
is derived from the original finite group; no comparison premise is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardRegularPrimeFrobeniusR8
open FiniteFieldFixedMatricesR3 StandardUnitaryMatrixActionsR7
namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (f : ℕ) (hq : Nat.card F=p^f)
include hq in
theorem commutes_F (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) :
    StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
      StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k := by
  have hY : matrixAction L (qFrobeniusEquiv F L) false
      (unitEmbedding (algebraMap F L) Y)=unitEmbedding (algebraMap F L) Y :=
    (StandardLinearFixedPointsR6.equiv F L n Y).property
  exact SpecialLinearPrimeWordRelationsR8.corrected_commutes_F L (Fin n) p F f hq
    k b false _ hY
end Linear
namespace Unitary
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ)
  [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F=p^f) (e : K→ₐ[F]L)
include hq in
theorem commutes_F (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) :
    StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
      StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k := by
  have hh := (StandardUnitaryFixedPointsR6.equiv F L n K hquad e Y).property
  have hY : matrixAction L (qFrobeniusEquiv F L) true
      (unitEmbedding e.toRingHom Y.val)=unitEmbedding e.toRingHom Y.val := by
    change StandardUnitaryFixedPointsR6.standardF F L n _=_ at hh
    rw [StandardUnitaryFixedPointsR6.standardF_apply] at hh
    exact hh
  exact SpecialLinearPrimeWordRelationsR8.corrected_commutes_F L (Fin n) p F f hq
    k b true _ hY
end Unitary
end Feit.StandardRegularPrimeFrobeniusR8
