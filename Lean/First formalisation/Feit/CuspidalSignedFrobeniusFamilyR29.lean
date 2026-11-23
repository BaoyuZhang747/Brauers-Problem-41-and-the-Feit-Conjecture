import Feit.ModularCyclicExtensionScalar
import Mathlib.RepresentationTheory.Character

/-!
# The unnormalized signed cohomology input

For the original split adjoint cuspidal datum, this records the actual
cuspidal-isotypic scalar-Frobenius filtration pieces of one Deligne–Lusztig
virtual character. The external interpretation identifies those pieces and
the full eigenvalue `b`; it is not inferred for an arbitrary `theta` below.

Lusztig, Rationality properties of unipotent representations (2002),
Theorem 2.18(a), gives the signed multiplicity ±1. Scalar filtration and the
inverse-pullback convention are recorded in the reviewed source proposal.
No root alpha, normalized extension, coefficient return or upper character
occurs in this input. No inhabitant is asserted by this file.
-/
noncomputable section
open scoped BigOperators
namespace Feit.CuspidalSignedFrobeniusFamilyR29

variable (K H : Type*) [Field K] [Group H]
  (psi : MulAut H) (f : ℕ) (b q : Kˣ) (theta : H → K)

/-- The literal finite signed family before scalar normalization. -/
structure Data where
  count : ℕ
  degree : Fin count → ℕ
  dimension : Fin count → ℕ
  multiplicity : Fin count → ℕ
  shift : Fin count → ℤ
  representation : (i : Fin count) → Representation K H (Fin (dimension i) → K)
  inversePullback : (i : Fin count) → (Module.End K (Fin (dimension i) → K))ˣ
  covariance : ∀ i h, (inversePullback i).val * representation i h * (inversePullback i).inv =
    representation i (psi h)
  scalarPower : ∀ i, inversePullback i ^ f =
    ModularCyclicExtension.scalarUnit ((b * q ^ shift i)⁻¹)
  isotypicTrace : ∀ i h, (representation i).character h = (multiplicity i : K) * theta h
  signedMultiplicity :
    (∑ i, (-1 : ℤ) ^ degree i * (multiplicity i : ℤ)) = 1 ∨
    (∑ i, (-1 : ℤ) ^ degree i * (multiplicity i : ℤ)) = -1

/-- The source scope retains characteristic zero, finiteness and positive
original period. Authentic adjoint/cuspidal/cohomological provenance is the
separate explicit interpretation boundary, not a generic algebraic predicate. -/
def Input : Prop :=
  CharZero K ∧ Finite H ∧ 0 < f ∧ Nonempty (Data K H psi f b q theta)

end Feit.CuspidalSignedFrobeniusFamilyR29
