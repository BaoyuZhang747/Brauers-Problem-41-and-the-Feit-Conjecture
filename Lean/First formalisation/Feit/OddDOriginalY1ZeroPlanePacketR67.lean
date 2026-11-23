import Feit.OddDOriginalY1NaturalInverterR67
import Feit.OddDOriginalCentralCharacterTwistsR57

/-! Original y1 packet preservation in the literal c=0 branch.
The natural parameter has only its plus/minus eigenspaces, so its square is
identity before projection. One odd coefficient exponent then fixes the SAME
dual parameter. The selected regular-dual lift differs by a rational central
kernel element, and the actual single q^2 cusp dictionary gives the ordinary
central twist and the SAME prescribed-chi packet consequence.

The original instantiation is in odd characteristic, s>=2, m=c=0, y=1 and
tau congruent s modulo2. The natural cover and canonical q^2 dictionary below
are the actual original ones; their population is not inferred from arbitrary
maps. No Spin-square, rational inverter, selected label-fixation, evaluated
charge, or packet outcome is supplied. No assertion covers the exceptional
positive odd-c/tau0 branch or concludes the beta field equality. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalY1ZeroPlanePacketR67

private theorem zero_plane_square
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : ℕ) (B : Module.Basis (OddDOriginalY1NaturalInverterR67.Index s 0) K V)
    (SO : Subgroup (V ≃ₗ[K] V)) (tNat : SO)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true))) :
    tNat ^ 2 = 1 := by
  apply Subtype.ext
  change (tNat : V ≃ₗ[K] V) ^ 2 = 1
  rw [pow_two]
  apply B.ext'
  rintro (⟨i, u⟩ | ⟨j, u⟩)
  · cases u with
    | false =>
      change (tNat : V ≃ₗ[K] V) ((tNat : V ≃ₗ[K] V) (B (.inl (i, false)))) =
        B (.inl (i, false))
      rw [hSPlus, hSPlus]
    | true =>
      change (tNat : V ≃ₗ[K] V) ((tNat : V ≃ₗ[K] V) (B (.inl (i, true)))) =
        B (.inl (i, true))
      rw [hSMinus, map_neg, hSMinus, neg_neg]
  · exact Fin.elim0 j

/-- The literal zero-plane natural action supplies the full-kappa packet
consequence for the SAME prescribed constituent, with one actual q^2 cusp. -/
theorem original_zero_plane_full_kappa_packet
    {K V H D Dtilde G HO O : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Group H] [Group D]
    [Group Dtilde] [Group G] [Finite G] [Group HO]
    (s : ℕ) (hs : 2 ≤ s)
    (B : Module.Basis (OddDOriginalY1NaturalInverterR67.Index s 0) K V)
    (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (natCover : H →* SO) (T : H) (tNat : SO) (hS : natCover T = tNat)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (pi : SO →* D) (sDual : D) (hParameter : pi tNat = sDual)
    (F : D →* D) (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hqF : ∀ z, q (Ftilde z) = F (q z))
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) (hR : ∀ z, z ∈ R ↔ Ftilde z = z)
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (orthogonal : O → Irr HO) (hOrthogonal : Function.Injective orthogonal)
    (cusp : O) (hCuspRat : ∀ z, ∃ a : ℚ, orthogonal cusp z = (a : ℂ))
    (coefficient : (ℂ ≃ₐ[ℚ] ℂ) → O → O)
    (hCoefficient : ∀ tau label z,
      orthogonal (coefficient tau label) z = tau (orthogonal label z))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → O → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tau : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (b : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime b (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ b) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ b) (coefficient tau0 label))
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde cusp)
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : Subgroup.center N,
      sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z :
        cyclotomicClosure) =
        (LinearCharacterGalois.closure chi.realization.centralCharacter z :
          cyclotomicClosure)) :
    ∃ nu : G →* ℂˣ,
      (∀ n : N, nu n = 1) ∧
      Irr.galoisConjugate hG sigma rho = rho.twist nu ∧
      (∀ psi : Irr N,
        Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma psi) rho ↔
          Irr.LiesAbove N.subtype psi rho) ∧
      Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma chi) rho := by
  have hNat2 : tNat ^ 2 = 1 := zero_plane_square s B SO tNat hSPlus hSMinus
  have hs2 : sDual ^ 2 = 1 := by
    simpa only [map_pow, map_one, hParameter] using congrArg pi hNat2
  obtain ⟨tau, hcompat⟩ := hcomplex sigma
  obtain ⟨b, hb, hcop, hpower, hanchor, hanchorPower⟩ :=
    OddDOriginalCentralCharacterTwistsR57.central_character_power_data
      N chi z0 omega hz02 hz0ne sigma tau hcompat hfix
  have hsb : sDual ^ b = sDual := by
    rw [pow_eq_pow_mod b hs2, Nat.odd_iff.mp hb, pow_one]
  let zRaw : Dtilde := sTilde⁻¹ * sTilde ^ b
  have hqz : q zRaw = 1 := by
    dsimp only [zRaw]
    rw [map_mul, map_inv, map_pow, hqs, hsb, inv_mul_cancel]
  have hFz : Ftilde zRaw = zRaw := by
    dsimp only [zRaw]
    rw [map_mul, map_inv, map_pow, hFsTilde]
  let z : ↥(q.ker ⊓ R) := ⟨zRaw, hqz, (hR zRaw).mpr hFz⟩
  have hprod : sTilde * (z : Dtilde) = sTilde ^ b := by
    change sTilde * (sTilde⁻¹ * sTilde ^ b) = sTilde ^ b
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hcoeff : coefficient tau cusp = cusp :=
    OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed orthogonal hOrthogonal
      tau (coefficient tau) (hCoefficient tau) cusp hCuspRat
  let nu : G →* ℂˣ := (lineEquiv z).comp (QuotientGroup.mk' N)
  have hnu : ∀ n : N, nu n = 1 := by
    intro n
    change lineEquiv z ((n : G) : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
  have htwist : Irr.galoisConjugate hG sigma rho = rho.twist nu := by
    rw [hrho]
    have hc := hCentral z cusp
    rw [hprod] at hc
    exact (hSV sigma tau b hcompat hcop hpower cusp).trans
      ((congrArg (character (sTilde ^ b)) hcoeff).trans hc)
  have hpacket :=
    OriginalCentralTwistPacketR57.liesAbove_iff N hG hN sigma rho nu hnu htwist
  exact ⟨nu, hnu, htwist, hpacket, (hpacket chi).mpr hchi⟩

end Feit.OddDOriginalY1ZeroPlanePacketR67
