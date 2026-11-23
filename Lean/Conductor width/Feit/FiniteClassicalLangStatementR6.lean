import Feit.FiniteFieldFixedMatricesR3

/-! PROPOSED old universal classical Lang interface. No input inhabitant,
source-specific conjugator, connected-Levi Lang property or manuscript
conclusion is asserted. No downstream use before exact primary review,
focused independent type/axiom acceptance and root registration.

The two actions are literal q-coefficient Frobenius and its composition
with inverse transpose on GL_n of the SAME algebraic closure. The source
requires positive rank and an algebraic, algebraically closed extension of
the finite field. The Lang orientation is g^-1 F(g). -/

noncomputable section
namespace Feit.FiniteClassicalLangStatementR6
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def linearFrobenius (n : ℕ) : MulAut (Matrix (Fin n) (Fin n) L)ˣ :=
  coefficients (qFrobeniusEquiv F L)

def unitaryFrobenius (n : ℕ) : MulAut (Matrix (Fin n) (Fin n) L)ˣ :=
  (linearFrobenius F L n).trans inverseTranspose

theorem linear_value (n : ℕ) (g : (Matrix (Fin n) (Fin n) L)ˣ) (i j : Fin n) :
    (linearFrobenius F L n g).val i j = g.val i j ^ Nat.card F :=
  qFrobeniusEquiv_apply F L (g.val i j)

theorem unitary_value (n : ℕ) (g : (Matrix (Fin n) (Fin n) L)ˣ) (i j : Fin n) :
    (unitaryFrobenius F L n g).val i j = g.inv j i ^ Nat.card F :=
  qFrobeniusEquiv_apply F L (g.inv j i)

theorem unitary_square (n : ℕ) (g : (Matrix (Fin n) (Fin n) L)ˣ) :
    unitaryFrobenius F L n (unitaryFrobenius F L n g) =
      coefficients ((qFrobeniusEquiv F L).trans (qFrobeniusEquiv F L)) g := by
  apply Units.ext
  rfl

theorem unitary_square_value (n : ℕ) (g : (Matrix (Fin n) (Fin n) L)ˣ) (i j : Fin n) :
    (unitaryFrobenius F L n (unitaryFrobenius F L n g)).val i j =
      g.val i j ^ (Nat.card F)^2 := by
  rw [unitary_square]
  change qFrobeniusEquiv F L (qFrobeniusEquiv F L (g.val i j)) = _
  rw [qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, ← pow_mul, pow_two]

/-- Proposed positive-rank universal linear Lang statement on actual GL. -/
def LinearStatement (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] : Prop :=
  ∀ (n : ℕ), 0 < n → Function.Surjective
    (fun g : (Matrix (Fin n) (Fin n) L)ˣ => g⁻¹ * linearFrobenius F L n g)

/-- Proposed positive-rank universal inverse-transpose Lang statement on actual GL. -/
def UnitaryStatement (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] : Prop :=
  ∀ (n : ℕ), 0 < n → Function.Surjective
    (fun g : (Matrix (Fin n) (Fin n) L)ˣ => g⁻¹ * unitaryFrobenius F L n g)

end Feit.FiniteClassicalLangStatementR6
