import Feit.ActualJordanModelUniquenessR3

/-! Transparent universal published input: nilpotent Jordan basis existence.
This is the arbitrary-field nilpotent corollary of Curtis--Reiner (1962),
Section 16, Theorem 16.10, printed p.99/PDF p.111, using K[X] and the
annihilator X^m. The PID scope is stated at printed p.91/PDF p.103.
It is a composite corollary, not a verbatim theorem called Jordan in that text.

The conclusion consists only of actual positive string lengths and a genuine
linear basis equivalence/intertwining. There is no partition label, uniqueness,
conjugacy, character or manuscript-specific conclusion in the input. This file
defines a proposition only; no axiom or inhabitant is declared. -/

universe u v
namespace Feit.NilpotentJordanBasisInputR3

def NilpotentJordanBasisInput : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V), IsNilpotent f →
      ∃ r : ℕ, ∃ lengths : Fin r → ℕ, (∀ i, 0 < lengths i) ∧
        ActualJordanModelUniquenessR3.HasStringModel K f lengths

end Feit.NilpotentJordanBasisInputR3
