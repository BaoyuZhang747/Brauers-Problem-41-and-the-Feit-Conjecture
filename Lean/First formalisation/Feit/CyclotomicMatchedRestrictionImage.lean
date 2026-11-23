import Feit.CyclotomicMatchedRestriction

/-!
# Exact transported automorphism image of a restricted matched pair

The normal-group identification transports the actual conjugation subgroup
to the actual restricted original action image, as an equality of subgroups
of `Aut(N)`, rather than merely an abstract isomorphism.
-/

noncomputable section
namespace Feit.CyclotomicMatchedPairData

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A) (E : Subgroup Ω) (hNE : N ≤ E)

theorem restriction_conjugation_transport (x : E) :
    MulAut.congr (Subgroup.subgroupOfEquivOfLe hNE)
      (conjugationAction (N.subgroupOf E) x) = (P.action (x : Ω) : MulAut N) := by
  apply MulEquiv.ext
  intro n
  obtain ⟨m, rfl⟩ := (Subgroup.subgroupOfEquivOfLe hNE).surjective n
  change Subgroup.subgroupOfEquivOfLe hNE
      (conjugationAction (N.subgroupOf E) x
        ((Subgroup.subgroupOfEquivOfLe hNE).symm (Subgroup.subgroupOfEquivOfLe hNE m))) = _
  rw [MulEquiv.symm_apply_apply]
  exact P.restriction_action_compatible E hNE x m

theorem restriction_action_image :
    (conjugationImage (N.subgroupOf E)).map
      (MulAut.congr (Subgroup.subgroupOfEquivOfLe hNE)).toMonoidHom =
      (P.action.comp E.subtype).range.map A.subtype := by
  ext a
  constructor
  · rintro ⟨b, ⟨x, rfl⟩, rfl⟩
    exact ⟨P.action (x : Ω), ⟨x, rfl⟩,
      (P.restriction_conjugation_transport E hNE x).symm⟩
  · rintro ⟨b, ⟨x, rfl⟩, rfl⟩
    exact ⟨conjugationAction (N.subgroupOf E) x, ⟨x, rfl⟩,
      P.restriction_conjugation_transport E hNE x⟩

theorem restriction_preimage_action_image (B : Subgroup A)
    (hinner : ∀ x : N, P.action (x : Ω) ∈ B) :
    (conjugationImage (N.subgroupOf (B.comap P.action))).map
      (MulAut.congr (Subgroup.subgroupOfEquivOfLe (P.normal_le_action_preimage B hinner))).toMonoidHom =
      B.map A.subtype := by
  rw [P.restriction_action_image (B.comap P.action) (P.normal_le_action_preimage B hinner),
    P.action_preimage_range B]

end Feit.CyclotomicMatchedPairData
