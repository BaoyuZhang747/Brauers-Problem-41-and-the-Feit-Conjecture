import Feit.E7OrderSixOriginalFullActorR48
import Feit.CentralInflationGeometryR11

/-! The literal natural actor required by both connected A1D6 branches.
The original inner/field/diagonal normal form and its actual lifts give
surjectivity by the retained R48 theorem; the same normal subgroup's trivial
centralizer gives injectivity. No actor equivalence or full-image equality is
assumed. This is geometry only: original E7 population remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6NaturalActorR54
open B3CoverFieldActionR44 CentralInflationGeometryR11

variable {S Omega : Type*} [Group S] [Fintype S] [Group Omega] [Finite Omega]

/- The normal subgroup and its original identification are unchanged in
the action, equivalence, inner image and inverse-inner equations. -/
theorem exists_natural_actor
    (K : Subgroup Omega) [K.Normal] (spin : S ≃* K)
    (hcentral : Subgroup.centralizer (K : Set Omega) = ⊥)
    (phi delta : MulAut S)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (fieldLift diagonalLift : Omega)
    (hfield : ∀ s : S, (spin (phi s) : Omega) = fieldLift * (spin s : Omega) * fieldLift⁻¹)
    (hdiagonal : ∀ s : S, (spin (delta s) : Omega) = diagonalLift * (spin s : Omega) * diagonalLift⁻¹) :
    ∃ e : Omega ≃* (⊤ : Subgroup (MulAut S)),
      (∀ g : Omega, (e g : MulAut S) = action K spin g) ∧
      K.map e.toMonoidHom = innerSubgroup (⊤ : Subgroup (MulAut S))
        (fun s => Subgroup.mem_top (MulAut.conj s)) ∧
      (∀ s : S, e (spin s : Omega) = innerMap (⊤ : Subgroup (MulAut S))
        (fun s => Subgroup.mem_top (MulAut.conj s)) s) ∧
      ∀ s : S, e.symm (innerMap (⊤ : Subgroup (MulAut S))
        (fun s => Subgroup.mem_top (MulAut.conj s)) s) = (spin s : Omega) := by
  let r := action K spin
  have htop := E7OrderSixOriginalFullActorR48.original_action_top
    K spin phi delta hform fieldLift diagonalLift hfield hdiagonal
  have hrange : r.range = ⊤ := by
    change ((MulAut.congr spin.symm).toMonoidHom.comp (conjugationAction K)).range = ⊤
    rw [MonoidHom.range_comp]
    exact htop
  have hinj : Function.Injective (conjugationAction K) := by
    apply (MonoidHom.ker_eq_bot_iff (conjugationAction K)).mp
    rw [conjugationAction_ker, hcentral]
  have hr : Function.Bijective r :=
    ⟨(MulAut.congr spin.symm).injective.comp hinj, MonoidHom.range_eq_top.mp hrange⟩
  let e : Omega ≃* (⊤ : Subgroup (MulAut S)) :=
    (MulEquiv.ofBijective r hr).trans Subgroup.topEquiv.symm
  have hp (s : S) : e (spin s : Omega) = innerMap (⊤ : Subgroup (MulAut S))
      (fun s => Subgroup.mem_top (MulAut.conj s)) s := by
    apply Subtype.ext
    exact action_normal K spin s
  refine ⟨e, (fun _ => rfl), ?_, hp, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨spin.symm ⟨x, hx⟩, ?_⟩
      change innerMap (⊤ : Subgroup (MulAut S))
        (fun s => Subgroup.mem_top (MulAut.conj s)) (spin.symm ⟨x, hx⟩) = e x
      simpa only [spin.apply_symm_apply] using (hp (spin.symm ⟨x, hx⟩)).symm
    · rintro _ ⟨s, rfl⟩
      exact ⟨spin s, (spin s).property, hp s⟩
  · intro s
    apply e.injective
    rw [e.apply_symm_apply, hp]

/- Once the same upper character is constructed, the same literal lifts
also identify its prescribed normal character's full stabilizer. -/
theorem same_upper_full_stabilizer
    (K : Subgroup Omega) [K.Normal] (spin : S ≃* K)
    (phi delta : MulAut S)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (fieldLift diagonalLift : Omega)
    (hfield : ∀ s : S, (spin (phi s) : Omega) = fieldLift * (spin s : Omega) * fieldLift⁻¹)
    (hdiagonal : ∀ s : S, (spin (delta s) : Omega) = diagonalLift * (spin s : Omega) * diagonalLift⁻¹)
    (rho : OrdinaryIrreducibleCharacter S) (X : OrdinaryIrreducibleCharacter Omega)
    (hX : ∀ s : S, X.character (spin s : Omega) = rho.character s) :
    (⊤ : Subgroup (MulAut S)) = rho.automorphismStabilizer := by
  have htop := E7OrderSixOriginalFullActorR48.original_action_top
    K spin phi delta hform fieldLift diagonalLift hfield hdiagonal
  have hstab := E7OrderSixOriginalFullActorR48.original_full_stabilizer
    K spin phi delta hform fieldLift diagonalLift hfield hdiagonal rho X hX
  exact htop.symm.trans hstab

end Feit.E7A1D6NaturalActorR54
