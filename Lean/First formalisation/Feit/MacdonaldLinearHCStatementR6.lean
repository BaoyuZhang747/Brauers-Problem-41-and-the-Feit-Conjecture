import Feit.CommonBoundedLinearPrimaryR6
import Feit.MarkedLinearStandardProjectionR6

/-! PROPOSED universal pointwise ordinary GL characteristic-product statement.
This module defines a closed Prop only. It supplies no inhabitant or axiom.
The evaluator, common scalar alphabet, polynomial product, actual rational
flag stabilizer, Levi projection and finite induction sum are all literal.
No irreducible label, marked partition, or character coefficient occurs.

Primary scope: Macdonald IV section 3, pp273--275, and IV (4.1), pp276--277.
Exact source/type review is required before treating this as a published input.
The same finite alphabet of periods at most N and N variables is used for
each degree l,v,l, with N=2*l+v. Zero ranks are included explicitly. -/

noncomputable section
open scoped BigOperators
universe u w
namespace Feit.MacdonaldLinearHCStatementR6
open MultialphabetSymmetricCoordinatesR3 FiniteScalarFrobeniusOrbitsR3
open CommonBoundedLinearPrimaryR6 MarkedLinearStandardProjectionR6

/-- Literal product in a common alphabet, with its actual weighted degree. -/
def tripleProduct {O : Type*} [Fintype O] [DecidableEq O]
    (d : O → ℕ) (N l v : ℕ)
    (A : space ℂ d N l) (B : space ℂ d N v) (C : space ℂ d N l) :
    space ℂ d N (2*l+v) :=
  ⟨A.val * B.val * C.val, by
    refine ⟨?_, ?_⟩
    · change MvPolynomial.IsWeightedHomogeneous _ _ (2*l+v)
      simpa only [show l+v+l = 2*l+v by omega] using
        (A.property.1.mul B.property.1).mul C.property.1
    · intro e
      rw [map_mul, map_mul, A.property.2 e, B.property.2 e, C.property.2 e]⟩

@[simp] theorem tripleProduct_val {O : Type*} [Fintype O] [DecidableEq O]
    (d : O → ℕ) (N l v : ℕ)
    (A : space ℂ d N l) (B : space ℂ d N v) (C : space ℂ d N l) :
    (tripleProduct d N l v A B C).val = A.val*B.val*C.val := rfl

variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{u,u})
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

/-- The actual diagonal-factor value on the actual rational parabolic. -/
def inflatedProduct (l v : ℕ)
    (A : space ℂ (linearDegree F L (n := 2*l+v)) (2*l+v) l)
    (B : space ℂ (linearDegree F L (n := 2*l+v)) (2*l+v) v)
    (C : space ℂ (linearDegree F L (n := 2*l+v)) (2*l+v) l)
    (p : standardParabolic F l v (2*l+v) rfl) : ℂ :=
  evaluate F L hJordan (2*l+v) l (by omega) h hb A
      (standardProjection F l v (2*l+v) rfl p).1 *
    evaluate F L hJordan (2*l+v) v (by omega) h hb B
      (standardProjection F l v (2*l+v) rfl p).2.1 *
    evaluate F L hJordan (2*l+v) l (by omega) h hb C
      (standardProjection F l v (2*l+v) rfl p).2.2

/-- Proposed source-shaped statement, not an asserted theorem. -/
def ProductEvaluationStatement : Prop := by
  classical
  exact ∀ (l v : ℕ)
    (A : space ℂ (linearDegree F L (n := 2*l+v)) (2*l+v) l)
    (B : space ℂ (linearDegree F L (n := 2*l+v)) (2*l+v) v)
    (C : space ℂ (linearDegree F L (n := 2*l+v)) (2*l+v) l)
    (g : (Matrix (Fin (2*l+v)) (Fin (2*l+v)) F)ˣ),
      evaluate F L hJordan (2*l+v) (2*l+v) le_rfl h hb
        (tripleProduct _ (2*l+v) l v A B C) g =
      inducedCharacterFunction (standardParabolic F l v (2*l+v) rfl)
        (inflatedProduct F L hJordan h hb l v A B C) g

end Feit.MacdonaldLinearHCStatementR6
