import Feit.BKNTKnownFamilies
import Feit.BKNTOriginalSourceConclusionR51

/-! The alternating branch of the manuscript's known-family application.
The precise established input is BKNT Theorem 7.17 in its strong Definition
3.1 form, including the universal covers of A6 and A7 through Lemma 5.2.
Actual family membership is an isomorphism to alternatingGroup (Fin n),
with n >= 5. No character theory or new family certificate is assumed beyond
that explicit published input, and no optional weaker condition is used. -/
noncomputable section
namespace Feit.BKNTAlternatingOriginalSourceR51

universe u

/-- The original source condition for an actual alternating simple-group model,
conditional only on the precise published strong inductive-family result. -/
theorem alternating_has_source
    (published : BKNT.AlternatingInductiveInput.{u})
    (S : NonabelianFiniteSimpleGroup.{u}) (hS : BKNT.IsAlternatingModel S) :
    HasCyclotomicSource S :=
  BKNTOriginalSourceConclusionR51.has_source_of_inductive_certificate S (published S hS)

end Feit.BKNTAlternatingOriginalSourceR51

run_cmd do
  match ← Lean.getConstInfo ``Feit.BKNTAlternatingOriginalSourceR51.alternating_has_source with
  | .thmInfo _ => Lean.logInfo "FEIT_EXPORT Feit.BKNTAlternatingOriginalSourceR51.alternating_has_source"
  | _ => throwError "Not a theorem"
