import Feit.CentralCharacter

/-! The two signs have their exact meaning on the actual order-two centre.
Positive means the whole central character is trivial; negative means the
same representation is faithful on the centre. This is not faithfulness on
the whole ambient group. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A7OriginalCentralFaithfulnessR44

variable {N : Type*} [Group N]

theorem center_eq_one_or (hZ : Nat.card (Subgroup.center N) = 2)
    (z : Subgroup.center N) (hz : z ≠ 1) (c : Subgroup.center N) : c = 1 ∨ c = z := by
  by_cases hc : c = 1
  · exact Or.inl hc
  · obtain ⟨w, hw, huniq⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center N)).mp hZ
    exact Or.inr ((huniq c hc).trans (huniq z hz).symm)

theorem trivial_center_of_positive (rho : OrdinaryIrreducibleCharacter N)
    (hZ : Nat.card (Subgroup.center N) = 2) (z : Subgroup.center N) (hz : z ≠ 1)
    (hvalue : rho.centralCharacter z = 1) : rho.centralCharacter = 1 := by
  apply MonoidHom.ext
  intro c
  rcases center_eq_one_or hZ z hz c with rfl | rfl
  · exact map_one _
  · exact hvalue

theorem faithful_center_of_negative (rho : OrdinaryIrreducibleCharacter N)
    (hZ : Nat.card (Subgroup.center N) = 2) (z : Subgroup.center N) (hz : z ≠ 1)
    (hvalue : rho.centralCharacter z = -1) :
    Function.Injective (rho.representation.comp (Subgroup.center N).subtype) := by
  apply rho.centralCharacter_injective_iff.mp
  apply (MonoidHom.ker_eq_bot_iff rho.centralCharacter).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro c hc
  rcases center_eq_one_or hZ z hz c with he | he
  · exact he
  · subst c
    have hc' : rho.centralCharacter z = 1 := hc
    have hbad : (-1 : ℂˣ) = 1 := hvalue.symm.trans hc'
    have hv := congrArg (fun x : ℂˣ => (x : ℂ)) hbad
    norm_num at hv

end Feit.E7A7OriginalCentralFaithfulnessR44
