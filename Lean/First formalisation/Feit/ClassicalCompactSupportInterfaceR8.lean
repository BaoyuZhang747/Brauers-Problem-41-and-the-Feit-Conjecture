import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6
import Feit.OrdinaryVirtualExpansionR2
import Mathlib.CategoryTheory.Endomorphism

/-! PROPOSED FIXED PUBLISHED COMPACT-SUPPORT INTERFACE -- DEFINITION ONLY.

No inhabitant or consumer is introduced. Independent exact source, expanded
type/axiom and pre-use review and root registration are required before use.

`PublishedCompactSupport` means ONE fixed classical compactly supported etale
cohomology construction. For each coefficient prime, fix its ordinary complex
realization and choose a basis independently of any acting finite group.
Its degreewise automorphism representation is INVERSE pullback. In the actual
CategoryTheory.Aut convention, (a*b).hom = b.hom >> a.hom; hence inverse pullback
is a genuine representation with the displayed group multiplication.

The finite-action representation is literal composition with this fixed
representation. No free Euler function, desired constituent multiplicity,
character, variety predicate or manuscript conclusion is a record field.
Support, isomorphism transport and integral/ell-independent finite-order trace
are separate exact classical universal clauses. Ordinary virtuality is derived
from checked representation decomposition, not an additional old input.

Primary scope: Deligne--Lusztig1976 sections0.2--0.5 and Proposition3.3;
BDR2017 section2.C. This file contains no DL-parabolic comparison, skew-series
transport or identification with a previously fixed induction operator.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
namespace Feit.ClassicalCompactSupportInterfaceR8

variable (k : Type) [Field k] (p : ℕ)

/-- Actual separated finite-type scheme over the specified field. -/
structure Geometry where
  obj : Over (Spec (CommRingCat.of k))
  locallyOfFiniteType : LocallyOfFiniteType obj.hom
  quasiCompact : QuasiCompact obj.hom
  closedDiagonal : IsClosedImmersion (pullback.diagonal obj.hom)

/-- A coefficient prime distinct from the geometric characteristic. -/
def CoefficientPrime := {ell : ℕ // ell.Prime ∧ ell ≠ p}

/-- Fixed published H_c, in a fixed basis. The representation of the full
scheme automorphism group is inverse pullback; the basis/carrier does not
depend on a chosen acting finite group. This is not an arbitrary Xi oracle. -/
structure PublishedCompactSupport where
  dimension : Geometry k → CoefficientPrime p → ℕ → ℕ
  lastDegree : Geometry k → CoefficientPrime p → ℕ
  automorphismRepresentation : ∀ (X : Geometry k) (ell : CoefficientPrime p) (i : ℕ),
    Representation ℂ (CategoryTheory.Aut X.obj) (Fin (dimension X ell i) → ℂ)

variable {k p}

/-- The literal finite-action representation on the fixed cohomology space. -/
def representation (C : PublishedCompactSupport k p) (X : Geometry k)
    (ell : CoefficientPrime p) {H : Type} [Group H]
    (action : H →* CategoryTheory.Aut X.obj) (i : ℕ) :
    Representation ℂ H (Fin (C.dimension X ell i) → ℂ) :=
  (C.automorphismRepresentation X ell i).comp action

/-- Actual alternating trace; there is no independently supplied class function. -/
def eulerTrace (C : PublishedCompactSupport k p) (X : Geometry k)
    (ell : CoefficientPrime p) {H : Type} [Group H]
    (action : H →* CategoryTheory.Aut X.obj) (h : H) : ℂ :=
  ∑ i ∈ Finset.range (C.lastDegree X ell + 1),
    (-1 : ℂ)^i * (representation C X ell action i).character h

/-- The source domain is inside the transparent statement, so it cannot be
silently dropped as an unused section binder. -/
def SupportInput (C : PublishedCompactSupport k p) : Prop :=
  IsAlgClosed k → p.Prime → CharP k p →
  ∀ (X : Geometry k) (ell : CoefficientPrime p) (i : ℕ),
    C.lastDegree X ell < i → C.dimension X ell i = 0

/-- Covariance of the fixed H_c spaces under an actual scheme isomorphism.
The linear equivalence is uniform in all scheme automorphisms. -/
def IsomorphismTransportInput (C : PublishedCompactSupport k p) : Prop :=
  IsAlgClosed k → p.Prime → CharP k p →
  ∀ (X Y : Geometry k) (ell : CoefficientPrime p) (e : X.obj ≅ Y.obj) (i : ℕ),
    ∃ E : (Fin (C.dimension X ell i) → ℂ) ≃ₗ[ℂ]
        (Fin (C.dimension Y ell i) → ℂ),
      ∀ (a : CategoryTheory.Aut X.obj) (v : Fin (C.dimension X ell i) → ℂ),
        E (C.automorphismRepresentation X ell i a v) =
          C.automorphismRepresentation Y ell i
            ((CategoryTheory.Aut.autMulEquivOfIso e) a) (E v)

/-- DL Proposition3.3 for the actual finite-order algebraic action.
The order may be divisible by p. No freeness or prime-to-p condition is added. -/
def IntegerTraceInput (C : PublishedCompactSupport k p) : Prop :=
  IsAlgClosed k → p.Prime → CharP k p →
  ∀ (X : Geometry k) (ell : CoefficientPrime p)
    (H : Type) [Group H] [Finite H]
    (action : H →* CategoryTheory.Aut X.obj) (h : H),
    ∃ z : ℤ, eulerTrace C X ell action h = (z : ℂ)

/-- The same finite-order alternating trace is independent of the coefficient
prime, with each fixed ordinary coefficient realization. -/
def CoefficientIndependenceInput (C : PublishedCompactSupport k p) : Prop :=
  IsAlgClosed k → p.Prime → CharP k p →
  ∀ (X : Geometry k) (ell ell' : CoefficientPrime p)
    (H : Type) [Group H] [Finite H]
    (action : H →* CategoryTheory.Aut X.obj) (h : H),
    eulerTrace C X ell action h = eulerTrace C X ell' action h

end Feit.ClassicalCompactSupportInterfaceR8
