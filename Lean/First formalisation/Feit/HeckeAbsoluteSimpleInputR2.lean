import Feit.CoxeterHeckePresentationR2
import Feit.AlgebraModuleScalarExtensionR2
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The precise absolute-simplicity corollary of Dipper--James--Mathas,
Theorem 3.30, for the actual type A and B presentations.

Their nonzero cell heads form a complete family of absolutely irreducible
modules over the coefficient field. Thus every actual simple module is
absolutely simple. We use this direct corollary and do not introduce an
unused abstract cell catalogue. For type B the Ariki--Koike roots are Q,-1;
for type A the level-one scalar generator is eliminated. These are the
literal quadratic/braid quotient normalizations defined in our presentation
module. The parameter q is a unit; Q is arbitrary. There is no positivity,
genericity or separation restriction, and no semisimplicity or splitting
conclusion in either input.

Absolute simplicity means simplicity under the constructed original-action
extension on the literal algebraic-closure tensor product, not a chosen
replacement representation. These universal propositions have no asserted
inhabitants in this module.
-/

noncomputable section
open scoped TensorProduct
universe u v
namespace Feit.HeckeAbsoluteSimpleInputR2
open CoxeterHeckePresentationR2 AlgebraModuleScalarExtensionR2

def SimpleAfterAlgebraicClosure (k A V : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] : Prop :=
  letI := extensionModule k (AlgebraicClosure k) A V
  IsSimpleModule (AlgebraicClosure k ⊗[k] A) (AlgebraicClosure k ⊗[k] V)

def TypeAAbsoluteSimpleInput : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ), 1 ≤ n → ∀ q : k, IsUnit q →
    ∀ (V : Type v) [AddCommGroup V] [Module k V] [Module (TypeA k n q) V]
      [IsScalarTower k (TypeA k n q) V] [IsSimpleModule (TypeA k n q) V]
      [FiniteDimensional k V], SimpleAfterAlgebraicClosure k (TypeA k n q) V

def TypeBAbsoluteSimpleInput : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ), 1 ≤ n → ∀ q Q : k, IsUnit q →
    ∀ (V : Type v) [AddCommGroup V] [Module k V] [Module (TypeB k n q Q) V]
      [IsScalarTower k (TypeB k n q Q) V] [IsSimpleModule (TypeB k n q Q) V]
      [FiniteDimensional k V], SimpleAfterAlgebraicClosure k (TypeB k n q Q) V

end Feit.HeckeAbsoluteSimpleInputR2
