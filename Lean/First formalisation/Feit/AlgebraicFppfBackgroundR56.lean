import Feit.AlgebraicHomogeneousQuotientStatementR8
import Mathlib.RingTheory.FinitePresentation

/-! PROPOSED PRECISE PUBLISHED BACKGROUND; NOT YET REGISTERED.

Local finite presentation is the concrete condition on induced affine-open
ring maps, using the cached finite-polynomial-presentation definition.
The five universal clauses below are restricted versions of Stacks tags
01TX/02FV, 01TR, 01TS, 01U7 and 01U9. They do not mention a Lang locus,
cohomology, character, parabolic, or an original manuscript conclusion.
No inhabitant of Statement is constructed or assumed as an axiom.
The existing Milne R8 registration is not enlarged by this definition.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
namespace Feit.AlgebraicFppfBackgroundR56
open AlgebraicHomogeneousQuotientStatementR8

/-- The all-affine-open formulation of local finite presentation, equivalent
to the affine-neighbourhood definition by Stacks 01TQ (29.22.2).
RingHom.FinitePresentation means a quotient of a finite-variable polynomial
algebra by a finitely generated ideal; it is not finite type renamed. -/
def LocallyFinitelyPresented {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∀ {U : Y.Opens} (_ : IsAffineOpen U) {V : X.Opens} (_ : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U), (f.appLE U V e).hom.FinitePresentation

/-- A singleton fppf cover, on the actual scheme morphism (Stacks 021M).
Flatness uses the existing literal stalk-map predicate. -/
def Fppf {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  Surjective f ∧ StalkFlat f ∧ LocallyFinitelyPresented f

/-- Five established universal background clauses. Independent source and
type review and a new explicit registration are required before use.
All arbitrary base-change test schemes are retained; none is assumed
Noetherian. No chosen original quotient or cover is a conclusion parameter. -/
structure Statement : Prop where
  lfp_over_field : ∀ (k : Type) [Field k]
    (X Y : Over (Spec (CommRingCat.of k))) (f : X ⟶ Y),
    LocallyOfFiniteType X.hom → LocallyOfFiniteType Y.hom →
      LocallyFinitelyPresented f.left
  lfp_baseChange : ∀ {X Y T : Scheme.{0}} (f : X ⟶ Y) (x : T ⟶ Y),
    LocallyFinitelyPresented f → LocallyFinitelyPresented (pullback.snd f x)
  lfp_comp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z),
    LocallyFinitelyPresented f → LocallyFinitelyPresented g →
      LocallyFinitelyPresented (f ≫ g)
  flat_baseChange : ∀ {X Y T : Scheme.{0}} (f : X ⟶ Y) (x : T ⟶ Y),
    StalkFlat f → StalkFlat (pullback.snd f x)
  flat_comp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z),
    StalkFlat f → StalkFlat g → StalkFlat (f ≫ g)

end Feit.AlgebraicFppfBackgroundR56
