import Feit.SelectedCentralScalarR6

/-!
Actual central characters agree on central elements related by the original
restriction map. The scalar action is derived from a nonzero constituent
intertwiner, and positive dimension identifies its scalar uniquely. This is
the common central-character transfer needed after the unequal source scalar
value calculation; it assumes neither a central value nor a kernel formula.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.ConstituentCentralCharacterR6

variable {A B : Type} [Group A] [Finite A] [Group B]

theorem centralCharacter_eq (q : A →* B) (χ : Irr A) (Ξ : Irr B)
    (hAbove : Irr.LiesAbove q χ Ξ) (z : Subgroup.center A)
    (w : Subgroup.center B) (hz : q z.val = w.val) :
    χ.realization.centralCharacter z = Ξ.realization.centralCharacter w := by
  have hs := SelectedCentralScalarR6.constituent_scalar q χ Ξ hAbove z.val w hz
  rw [χ.realization.representation_center z] at hs
  apply Units.ext
  have hv := congrArg
    (fun T : Module.End ℂ (Fin χ.realization.dimension → ℂ) =>
      T (fun _ => 1) ⟨0, χ.realization.degree_pos⟩) hs
  simpa using hv

end Feit.ConstituentCentralCharacterR6
