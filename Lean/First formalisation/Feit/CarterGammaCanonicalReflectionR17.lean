import Feit.CarterGammaReflectionClosureR16
import Feit.CarterRelativeReflectionUniqueR16
import Feit.LineDisplacementReflectionR17

/-! A canonical reflection on the original quotient for each actual relative
Gamma vector. Its original Weyl witness is chosen from the proved existence
theorem, and finite-Weyl uniqueness removes dependence on that witness.
The dual functional is the coordinate of the actual displacement. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaCanonicalReflectionR17
open CarterSplitRootCarrierR14 CarterRelativeActionR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)

def chosenWeyl : D.W :=
  (CarterGammaReflectionClosureR16.exists_actual_reflection
    C hBN hroot hgeo longest J rho q hq).choose

theorem chosen_pair : pairStabilizes C J rho
    (chosenWeyl C hBN hroot hgeo longest J rho q hq) :=
  (CarterGammaReflectionClosureR16.exists_actual_reflection
    C hBN hroot hgeo longest J rho q hq).choose_spec.choose

theorem chosen_spec :
    (chosenWeyl C hBN hroot hgeo longest J rho q hq) ^ 2 = 1 ∧
    Function.Involutive (relativeEquiv C J _
      (chosen_pair C hBN hroot hgeo longest J rho q hq).1) ∧
    relativeEquiv C J _ (chosen_pair C hBN hroot hgeo longest J rho q hq).1 q = -q ∧
    (∀ x : X ⧸ C.rootSpan J, relativeEquiv C J _
      (chosen_pair C hBN hroot hgeo longest J rho q hq).1 x - x ∈
        Submodule.span ℚ {q}) ∧
    (relativeEquiv C J _ (chosen_pair C hBN hroot hgeo longest J rho q hq).1) ''
      relativeGamma C hgeo longest J rho = relativeGamma C hgeo longest J rho :=
  (CarterGammaReflectionClosureR16.exists_actual_reflection
    C hBN hroot hgeo longest J rho q hq).choose_spec.choose_spec

def action : (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan J) :=
  relativeEquiv C J _ (chosen_pair C hBN hroot hgeo longest J rho q hq).1

theorem action_neg : action C hBN hroot hgeo longest J rho q hq q = -q :=
  (chosen_spec C hBN hroot hgeo longest J rho q hq).2.2.1

theorem action_line (x : X ⧸ C.rootSpan J) :
    action C hBN hroot hgeo longest J rho q hq x - x ∈ Submodule.span ℚ {q} :=
  (chosen_spec C hBN hroot hgeo longest J rho q hq).2.2.2.1 x

theorem action_involutive : Function.Involutive (action C hBN hroot hgeo longest J rho q hq) :=
  (chosen_spec C hBN hroot hgeo longest J rho q hq).2.1

theorem action_image :
    (action C hBN hroot hgeo longest J rho q hq) '' relativeGamma C hgeo longest J rho =
      relativeGamma C hgeo longest J rho :=
  (chosen_spec C hBN hroot hgeo longest J rho q hq).2.2.2.2

theorem action_eq_actual (w : D.W) (hw : C.imageSimple w J = J)
    (hneg : relativeEquiv C J w hw q = -q)
    (hline : ∀ x, relativeEquiv C J w hw x - x ∈ Submodule.span ℚ {q}) :
    action C hBN hroot hgeo longest J rho q hq = relativeEquiv C J w hw :=
  CarterRelativeReflectionUniqueR16.eq_of_negating_line C J _ w
    (chosen_pair C hBN hroot hgeo longest J rho q hq).1 hw q
    (action_neg C hBN hroot hgeo longest J rho q hq) hneg
    (action_line C hBN hroot hgeo longest J rho q hq) hline

theorem action_eq_of_span_eq (q' : X ⧸ C.rootSpan J)
    (hq' : q' ∈ relativeGamma C hgeo longest J rho)
    (hspan : Submodule.span ℚ {q} = Submodule.span ℚ {q'}) :
    action C hBN hroot hgeo longest J rho q hq =
      action C hBN hroot hgeo longest J rho q' hq' := by
  have hmem : q ∈ Submodule.span ℚ {q'} := by
    rw [← hspan]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  apply action_eq_actual C hBN hroot hgeo longest J rho q hq
    (chosenWeyl C hBN hroot hgeo longest J rho q' hq')
    (chosen_pair C hBN hroot hgeo longest J rho q' hq').1
  · change action C hBN hroot hgeo longest J rho q' hq' q = -q
    rw [← hc, map_smul, action_neg, smul_neg]
  · intro x
    rw [hspan]
    exact action_line C hBN hroot hgeo longest J rho q' hq' x

include hq in
theorem vector_ne_zero : q ≠ 0 := by
  intro hz
  exact CarterAdmissibleRelativeRootR15.zero_not_mem_relativeGamma
    C hgeo longest J rho (hz ▸ hq)

def coroot : Module.Dual ℚ (X ⧸ C.rootSpan J) :=
  LineDisplacementReflectionR17.coroot (action C hBN hroot hgeo longest J rho q hq)
    q (vector_ne_zero C hgeo longest J rho q hq)
    (action_line C hBN hroot hgeo longest J rho q hq)

theorem coroot_self : coroot C hBN hroot hgeo longest J rho q hq q = 2 :=
  LineDisplacementReflectionR17.coroot_self _ _ _ _
    (action_neg C hBN hroot hgeo longest J rho q hq)

theorem action_eq_reflection :
    action C hBN hroot hgeo longest J rho q hq =
      Module.reflection (coroot_self C hBN hroot hgeo longest J rho q hq) :=
  LineDisplacementReflectionR17.eq_reflection _ _ _ _
    (action_neg C hBN hroot hgeo longest J rho q hq)

theorem coroot_unique (f : Module.Dual ℚ (X ⧸ C.rootSpan J))
    (hf : ∀ x, action C hBN hroot hgeo longest J rho q hq x = x - f x • q) :
    coroot C hBN hroot hgeo longest J rho q hq = f :=
  LineDisplacementReflectionR17.coroot_unique _ _ _ _ f hf

end Feit.CarterGammaCanonicalReflectionR17
