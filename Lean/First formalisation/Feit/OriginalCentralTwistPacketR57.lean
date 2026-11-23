import Feit.OrdinaryCyclotomicPacketsR6
import Feit.CharacterTwistRestrictionR3

/-! The SAME restriction packet under an actual central twist of rho.
The coefficient action is the retained direct sigma action; its inverse is
sigma inverse. Only the actual line is trivial on N. No fixation of rho,
normality/cyclicity, packet cardinality or projector hypothesis is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.OriginalCentralTwistPacketR57

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G)
  (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
  (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (rho : Irr G) (nu : G →* ℂˣ)
  (hnu : ∀ n : N, nu n = 1)
  (htwist : Irr.galoisConjugate hG sigma rho = rho.twist nu)

include hG hnu htwist in
/-- Every actual restriction multiplicity is fixed by this coefficient action. -/
theorem pairing_eq (theta : Irr N) :
    characterInnerProduct (Irr.galoisConjugate hN sigma theta : N → ℂ)
      ((rho : G → ℂ) ∘ N.subtype) =
    characterInnerProduct (theta : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) := by
  have hvalue : ∀ g : G, rho.twist nu g = (sigma (rho.closureValue g) : ℂ) := by
    intro g
    rw [← htwist]
    exact Irr.galoisConjugate_apply hG sigma rho g
  have hres : ((rho.twist nu : G → ℂ) ∘ N.subtype) =
      ((rho : G → ℂ) ∘ N.subtype) := by
    simpa only [MonoidHom.id_comp] using
      CharacterTwistRestrictionR3.irr_character_comp nu N.subtype hnu
        (MonoidHom.id ℂˣ) rho
  have hp := OrdinaryCyclotomicPacketsR6.pairing_eq_of_values N.subtype sigma
    theta (Irr.galoisConjugate hN sigma theta) rho (rho.twist nu)
    (Irr.galoisConjugate_apply hN sigma theta) hvalue
  rw [hres] at hp
  exact hp

include hG hnu htwist in
theorem liesAbove_iff (theta : Irr N) :
    Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma theta) rho ↔
      Irr.LiesAbove N.subtype theta rho := by
  unfold Irr.LiesAbove
  rw [pairing_eq N hG hN sigma rho nu hnu htwist theta]

include hG hnu htwist in
/-- The image is the literal constituent set of the SAME rho. -/
theorem packet_image :
    Irr.galoisConjugate hN sigma '' {theta : Irr N | Irr.LiesAbove N.subtype theta rho} =
      {theta : Irr N | Irr.LiesAbove N.subtype theta rho} := by
  ext theta
  constructor
  · rintro ⟨eta, heta, rfl⟩
    exact (liesAbove_iff N hG hN sigma rho nu hnu htwist eta).mpr heta
  · intro htheta
    obtain ⟨eta, rfl⟩ := (Irr.galoisEquiv hN sigma).surjective theta
    exact ⟨eta, (liesAbove_iff N hG hN sigma rho nu hnu htwist eta).mp htheta, rfl⟩

/-- Restrict the actual coefficient permutation to the SAME restriction packet. -/
def packetGaloisEquiv :
    Equiv.Perm {theta : Irr N // Irr.LiesAbove N.subtype theta rho} :=
  (Irr.galoisEquiv hN sigma).subtypeEquiv
    (fun theta => (liesAbove_iff N hG hN sigma rho nu hnu htwist theta).symm)

theorem packetGaloisEquiv_apply
    (theta : {theta : Irr N // Irr.LiesAbove N.subtype theta rho}) :
    (packetGaloisEquiv N hG hN sigma rho nu hnu htwist theta).val =
      Irr.galoisConjugate hN sigma theta.val := rfl

/-- The inverse uses sigma inverse; no separate inverse-twist hypothesis is needed. -/
theorem packetGaloisEquiv_symm_apply
    (theta : {theta : Irr N // Irr.LiesAbove N.subtype theta rho}) :
    ((packetGaloisEquiv N hG hN sigma rho nu hnu htwist).symm theta).val =
      Irr.galoisConjugate hN sigma⁻¹ theta.val := rfl

end Feit.OriginalCentralTwistPacketR57
