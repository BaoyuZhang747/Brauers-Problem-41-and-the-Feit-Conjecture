import Feit.E7DiagonalCarrierReturnsR38
import Feit.G2OriginalOddMatchedPairR28

/-! Join the actual smaller-field carrier ratio to the same upper quotient line.
The ratio premise is the native Carrier127 output; no new character is chosen. -/
noncomputable section
namespace Feit.E7OddSameLowerReturnR39
open CyclicNormCarrier G2OriginalOddMatchedPairR28

variable {G : Type*} [Group G] [Finite G]

/-- The same Y has the prescribed whole return, by restricting it to the base. -/
theorem same_linear_return (D B : Subgroup G) [D.Normal] (h : G)
    (hBD : B ≤ D) (alpha : cyclotomicClosureˣ)
    (Y : carrier B h →* ℂˣ)
    (hYh : Y (generator B h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ellD : G ⧸ D →* ℂˣ)
    (hD : ∀ x : carrier B h, (x : G) ∈ D →
      (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x = 1)
    (hgen : ellD (QuotientGroup.mk' D h) =
      CyclotomicKummerCocycle.complexRatio alpha sigma) :
    LinearCharacterGalois.coefficient sigma Y =
      (ellD.comp ((QuotientGroup.mk' D).comp (carrier B h).subtype)) * Y := by
  let beta : B →* ℂˣ := Y.comp (Subgroup.inclusion (le_carrier B h))
  have hfix : LinearCharacterGalois.coefficient sigma beta = beta := by
    apply MonoidHom.ext
    intro b
    let bH : carrier B h := Subgroup.inclusion (le_carrier B h) b
    have hcl : (LinearCharacterGalois.closure beta b : cyclotomicClosure) =
        (LinearCharacterGalois.closure Y bH : cyclotomicClosure) := by
      apply Subtype.ext
      simpa only [LinearCharacterGalois.closure_coe] using
        (show (beta b : ℂ) = (Y bH : ℂ) from rfl)
    have hr : LinearCharacterGalois.coefficient sigma Y bH * (Y bH)⁻¹ = 1 := by
      simpa only [MonoidHom.mul_apply, MonoidHom.inv_apply] using hD bH (hBD b.property)
    have he : LinearCharacterGalois.coefficient sigma Y bH = Y bH :=
      mul_inv_eq_one.mp hr
    apply Units.ext
    calc
      (LinearCharacterGalois.coefficient sigma beta b : ℂ) =
          (sigma (LinearCharacterGalois.closure Y bH : cyclotomicClosure) : ℂ) := by
        rw [LinearCharacterGalois.coefficient_coe, hcl]
      _ = (Y bH : ℂ) := by
        simpa only [LinearCharacterGalois.coefficient_coe] using
          congrArg (fun u : ℂˣ => (u : ℂ)) he
      _ = (beta b : ℂ) := rfl
  exact E7DiagonalCarrierReturnsR38.coefficient_return D B h hBD beta alpha Y
    (fun _ => rfl) hYh sigma ellD hfix hgen

/-- Inflate the same upper line through S≤D and retain both original characters. -/
theorem same_quotient_return (D S B : Subgroup G) [D.Normal] [S.Normal]
    (hSD : S ≤ D) (hBD : B ≤ D) (h phi : G)
    (hcoset : QuotientGroup.mk' S h = QuotientGroup.mk' S phi)
    (alpha : cyclotomicClosureˣ) (Y : carrier B h →* ℂˣ)
    (hYh : Y (generator B h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ellD : G ⧸ D →* ℂˣ)
    (hD : ∀ x : carrier B h, (x : G) ∈ D →
      (LinearCharacterGalois.coefficient sigma Y * Y⁻¹) x = 1)
    (hphi : ellD (QuotientGroup.mk' D phi) =
      CyclotomicKummerCocycle.complexRatio alpha sigma)
    (X : Irr G) (hG : BrauerRealisationInput G)
    (hH : BrauerRealisationInput (carrier B h))
    (hX : Irr.galoisConjugate hG sigma X = X.twist (ellD.comp (QuotientGroup.mk' D))) :
    ∃ ellS : G ⧸ S →* ℂˣ,
      (∀ q, ellS q = ellD (QuotientGroup.map S D (MonoidHom.id G) hSD q)) ∧
      Irr.galoisConjugate hG sigma X = X.twist (ellS.comp (QuotientGroup.mk' S)) ∧
      Irr.galoisConjugate hH sigma (linearIrr Y) =
        (linearIrr Y).twist (ellS.comp ((QuotientGroup.mk' S).comp (carrier B h).subtype)) := by
  let qSD : G ⧸ S →* G ⧸ D := QuotientGroup.map S D (MonoidHom.id G) hSD
  have hq (g : G) : qSD (QuotientGroup.mk' S g) = QuotientGroup.mk' D g := rfl
  have hhD : QuotientGroup.mk' D h = QuotientGroup.mk' D phi := by
    simpa only [hq] using congrArg qSD hcoset
  have hgen : ellD (QuotientGroup.mk' D h) =
      CyclotomicKummerCocycle.complexRatio alpha sigma := by
    rw [hhD]
    exact hphi
  have hreturn := same_linear_return D B h hBD alpha Y hYh sigma ellD hD hgen
  let ellS : G ⧸ S →* ℂˣ := ellD.comp qSD
  have hcomp : ellS.comp (QuotientGroup.mk' S) = ellD.comp (QuotientGroup.mk' D) := by
    ext g
    rfl
  have hcompH : ellS.comp ((QuotientGroup.mk' S).comp (carrier B h).subtype) =
      ellD.comp ((QuotientGroup.mk' D).comp (carrier B h).subtype) := by
    ext g
    rfl
  refine ⟨ellS, (fun _ => rfl), ?_, ?_⟩
  · rw [hcomp]
    exact hX
  · rw [hcompH]
    exact linear_galois_twist Y _ hH sigma hreturn

end Feit.E7OddSameLowerReturnR39
