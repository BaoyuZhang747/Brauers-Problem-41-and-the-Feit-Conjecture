import Feit.AlgebraicFppfBackgroundR56

/-! Proposed precise published background, not yet registered.
Stacks 021M identifies the existing concrete singleton Fppf condition;
022C makes that covering fpqc, and 023Q gives effective descent of
morphisms into any scheme. This is only that single universal clause,
on the actual imported Scheme carrier. No original Lang locus,
Deligne--Lusztig variety, cohomology or character appears in the clause.
No inhabitant or axiom is introduced. Source review, native definition
checks and explicit new registration remain required before application.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
namespace Feit.AlgebraicFppfSchemeDescentStatementR56

/-- The singleton, Type0 instance of representable fpqc sheaf descent
(Stacks 35.13.7, tag023Q), restricted to fppf covers by tag022C.
There is no extra quasi-compactness or Noetherian test-scheme premise. -/
def Statement : Prop :=
  ∀ {X Y Z : Scheme.{0}} (e : X ⟶ Y),
    AlgebraicFppfBackgroundR56.Fppf e →
    ∀ (g : X ⟶ Z),
      pullback.fst e e ≫ g = pullback.snd e e ≫ g →
      ∃! h : Y ⟶ Z, e ≫ h = g

end Feit.AlgebraicFppfSchemeDescentStatementR56
