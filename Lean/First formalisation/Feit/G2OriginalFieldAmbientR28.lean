import Feit.G2OriginalFaithfulAmbientR28
import Feit.CyclicSquareAmbientR19

/-! The field cyclic ambient is the literal square subgroup of the original
exceptional ambient. Its faithful action and action image are restrictions of
the original pinned dictionary, with no new automorphism classification. -/
noncomputable section
namespace Feit.G2OriginalFieldAmbientR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f hr)

local notation "phi" => automorphism sigma (2 * f) hr

theorem action_square :
    CyclicLiftSourceTransportR14.action (phi ^ 2) =
      (CyclicLiftSourceTransportR14.action phi).comp (CyclicSquareAmbientR19.inclusion phi) := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro g
  rw [MonoidHom.comp_apply, CyclicLiftSourceTransportR14.action_apply,
    CyclicLiftSourceTransportR14.action_apply]
  rfl

include A in
theorem centralizer_eq_bot :
    Subgroup.centralizer (normal (phi ^ 2) : Set (Ambient (phi ^ 2))) = ⊥ := by
  have hf : Function.Injective (CyclicLiftSourceTransportR14.action (phi ^ 2)) := by
    rw [action_square sigma f hr, G2OriginalFaithfulAmbientR28.action_eq sigma f hr A]
    exact A.equivalence.injective.comp (CyclicSquareAmbientR19.inclusion_injective phi)
  calc
    Subgroup.centralizer (normal (phi ^ 2) : Set (Ambient (phi ^ 2))) =
        (conjugationAction (normal (phi ^ 2))).ker := (conjugationAction_ker _).symm
    _ = (CyclicLiftSourceTransportR14.action (phi ^ 2)).ker :=
      (MonoidHom.ker_mulEquiv_comp (conjugationAction (normal (phi ^ 2)))
        (MulAut.congr (normalEquiv (phi ^ 2)).symm)).symm
    _ = ⊥ := MonoidHom.ker_eq_bot _ hf

theorem action_image :
    (conjugationImage (normal (phi ^ 2))).map
      (MulAut.congr (normalEquiv (phi ^ 2)).symm).toMonoidHom =
        (CyclicSquareAmbientR19.squareSubgroup phi).map A.equivalence.toMonoidHom := by
  rw [← MonoidHom.range_comp]
  change (CyclicLiftSourceTransportR14.action (phi ^ 2)).range = _
  rw [action_square sigma f hr, G2OriginalFaithfulAmbientR28.action_eq sigma f hr A,
    MonoidHom.range_comp]
  rfl

end Feit.G2OriginalFieldAmbientR28
