import Feit.E6LowerReturnComparisonR38
import Feit.E7MixedOriginalLowerGaloisR49
import Feit.CyclicNormCommonReturn
import Feit.CyclicNormGaloisRestriction

/-! Original ZERO EZ6 all-coefficient return attachment. The two cocycles
are the canonical return of the SAME upper X pulled to the actual lower H,
and the literal coefficient ratio of the SAME lower Y. Their kernel
agreement follows from their value fields in E. The retained generator-
kernel theorem extends the single selected phase comparison. The split
and twisted callers derive that comparison and the lower field from the
actual R38 carrier values. No cyclicity of the entire group quotient is
assumed, and no common return is an input. Geometric population and the
same selected X/phase/carrier remain original internal obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroCommonReturnR55
open CyclicNormCarrier

/-- Coefficient transport commutes with the literal subgroup/quotient map. -/
theorem coefficient_pullback {Q H : Type*} [Group Q] [Finite Q] [Group H] [Finite H]
    (q : H →* Q) (l : Q →* ℂˣ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    LinearCharacterGalois.coefficient sigma (l.comp q) =
      (LinearCharacterGalois.coefficient sigma l).comp q := by
  have hc (h : H) : LinearCharacterGalois.closure (l.comp q) h =
      LinearCharacterGalois.closure l (q h) := by
    apply Units.ext
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe]
    rfl
  apply MonoidHom.ext
  intro h
  apply Units.ext
  change (LinearCharacterGalois.coefficient sigma (l.comp q) h : ℂ) =
    (LinearCharacterGalois.coefficient sigma l (q h) : ℂ)
  rw [LinearCharacterGalois.coefficient_coe, LinearCharacterGalois.coefficient_coe, hc]

variable {A : Type*} [Group A] [Finite A]
    (D : Subgroup A) [D.Normal] (theta : Irr D) (X : CharacterExtensions D theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)

/-- The actual return laws, SAME value fields and one generator comparison
force the coefficient equation for every automorphism fixing K. -/
theorem all_coefficient_returns (H : Subgroup A) (Y : H →* ℂˣ)
    (hX : X.val.field ≤ E) (hY : characterField (fun h => (Y h : ℂ)) ≤ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : LinearCharacterGalois.coefficient tau.val Y =
      ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau).comp
        ((QuotientGroup.mk' D).comp H.subtype)) * Y) :
    ∀ sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
      LinearCharacterGalois.coefficient sigma.val Y =
        ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sigma).comp
          ((QuotientGroup.mk' D).comp H.subtype)) * Y := by
  let q := (QuotientGroup.mk' D).comp H.subtype
  let u : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup →*
      MulAut (H →* ℂˣ) := LinearCharacterGalois.coefficientAction.comp
        (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup.subtype
  let upper := fun sigma =>
    (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sigma).comp q
  let lower := fun sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup =>
    LinearCharacterGalois.coefficient sigma.val Y / Y
  have hu : CyclicNormCocycle.IsCocycle u upper := by
    intro sigma delta
    change (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA
      (sigma * delta)).comp q = _
    rw [CyclicNormExtensionReturns.returnLine_mul]
    change ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sigma) *
      LinearCharacterGalois.coefficient sigma.val
        (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA delta)).comp q =
      (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sigma).comp q *
        LinearCharacterGalois.coefficient sigma.val
          ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA delta).comp q)
    rw [coefficient_pullback q
      (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA delta) sigma.val]
    rfl
  have hl : CyclicNormCocycle.IsCocycle u lower :=
    E7MixedOriginalLowerGaloisR49.scalar_ratio_cocycle u Y
  have he : upper = lower := by
    apply CyclicNormCocycle.eq_of_generator_and_kernel u upper lower hu hl
      (CyclicNormGaloisRestriction.restriction K E hKE hE) tau hgen
    · change (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau).comp q =
        LinearCharacterGalois.coefficient tau.val Y / Y
      rw [hphase]
      exact (mul_div_cancel_right _ Y).symm
    · intro sigma hs
      have hfix := (CyclicNormGaloisRestriction.restriction_eq_one_iff K E hKE hE sigma).mp hs
      have hupper := CyclicNormExtensionReturns.returnLine_eq_one_of_fixed D theta X K
        (hKE.trans hE) htheta hA sigma (fun x hx => hfix x (hX hx))
      have hlower : LinearCharacterGalois.coefficient sigma.val Y = Y := by
        apply MonoidHom.ext
        intro h
        apply Units.ext
        have hmem : (LinearCharacterGalois.closure Y h : ℂ) ∈ E := by
          simpa only [LinearCharacterGalois.closure_coe] using hY (mem_characterField (fun h => (Y h : ℂ)) h)
        have hf := hfix (LinearCharacterGalois.closure Y h) hmem
        exact (LinearCharacterGalois.coefficient_coe sigma.val Y h).trans
          ((congrArg (fun z : cyclotomicClosure => (z : ℂ)) hf).trans
            (LinearCharacterGalois.closure_coe Y h))
      change (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sigma).comp q =
        LinearCharacterGalois.coefficient sigma.val Y / Y
      calc
        (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sigma).comp q =
            (1 : (A ⧸ D) →* ℂˣ).comp q :=
          congrArg (fun l : (A ⧸ D) →* ℂˣ => l.comp q) hupper
        _ = 1 := rfl
        _ = Y / Y := (div_self' Y).symm
        _ = LinearCharacterGalois.coefficient sigma.val Y / Y :=
          congrArg (fun l : H →* ℂˣ => l / Y) hlower.symm
  intro sigma
  have hm := congrArg (fun l : H →* ℂˣ => l * Y) (congrFun he sigma)
  change _ = (LinearCharacterGalois.coefficient sigma.val Y / Y) * Y at hm
  have hc : (LinearCharacterGalois.coefficient sigma.val Y / Y) * Y =
      LinearCharacterGalois.coefficient sigma.val Y := by
    apply MonoidHom.ext
    intro h
    change (LinearCharacterGalois.coefficient sigma.val Y h / Y h) * Y h =
      LinearCharacterGalois.coefficient sigma.val Y h
    exact div_mul_cancel _ _
  exact (hm.trans hc).symm

variable {r : ℕ}
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)

include hR in
/-- Split ZERO: the actual base, graph and lift values of this Y give its
field and its one-generator return. Both literal matrix returns follow. -/
theorem split_common_returns (C : Subgroup A) (hCD : C ≤ D)
    {F Gamma : Type*} [Group F] [Group Gamma]
    (e : A ⧸ D ≃* F × Gamma) (gamma phi h : A) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' D gamma) = (1, g))
    (hg : Subgroup.zpowers g = ⊤)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (beta0 : carrier C gamma →* ℂˣ)
    (hbeta0 : ∀ c : C, beta0 (Subgroup.inclusion (le_carrier C gamma) c) = beta c)
    (hbetaGamma : beta0 (generator C gamma) = 1)
    (t : cyclotomicClosureˣ) (Y : carrier (carrier C gamma) h →* ℂˣ)
    (hYB : ∀ c : carrier C gamma,
      Y (Subgroup.inclusion (le_carrier (carrier C gamma) h) c) = beta0 c)
    (hYh : Y (generator (carrier C gamma) h) = Units.map cyclotomicClosure.subtype.toMonoidHom t)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D gamma) = 1) :
    ∀ sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
      Nonempty (CyclotomicCommonReturn D (carrier (carrier C gamma) h)
        R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  have hbeta0E : characterField (fun c => (beta0 c : ℂ)) ≤ E := by
    rw [E6OriginalCarrierFieldsR38.carrier_field C gamma beta beta0 1 hbeta0 hbetaGamma]
    apply sup_le (hbetaK.trans hKE)
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact E.one_mem
  have hYE : characterField (fun y => (Y y : ℂ)) ≤ E := by
    rw [E6OriginalCarrierFieldsR38.carrier_field (carrier C gamma) h beta0 Y
      (Units.map cyclotomicClosure.subtype.toMonoidHom t) hYB hYh]
    apply sup_le hbeta0E
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact htE
  have hfix : ∀ z : cyclotomicClosure, (z : ℂ) ∈ K → tau.val z = z := by
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ tau.val).mp tau.property z
      ((IntermediateField.mem_restrict (hKE.trans hE) z).mpr hz)
  have hfirst := E6LowerReturnComparisonR38.split_lower_return D C hCD e gamma phi h g
    hgamma hg hh beta beta0 hbeta0 hbetaGamma t Y hYB hYh K hbetaK tau.val hfix
    (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau) hphase hgraph
  have hall := all_coefficient_returns D theta X K E hKE hE htheta hA
    (carrier (carrier C gamma) h) Y hX hYE tau hgen hfirst
  intro sigma
  exact CyclicNormCommonReturn.commonReturn D theta X K (hKE.trans hE) htheta hA R hR
    (carrier (carrier C gamma) h) Y sigma (hall sigma)

include hR in
/-- Twisted ZERO: retain the SAME carrier and its actual h-power value;
the graph factor was already derived inside the R38 line construction. -/
theorem twisted_common_returns (C : Subgroup A) (hCD : C ≤ D)
    (phi h : A) (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (t : cyclotomicClosureˣ) (Y : carrier C h →* ℂˣ)
    (hYB : ∀ c : C, Y (Subgroup.inclusion (le_carrier C h) c) = beta c)
    (hYh : Y (generator C h) = Units.map cyclotomicClosure.subtype.toMonoidHom t)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val) :
    ∀ sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
      Nonempty (CyclotomicCommonReturn D (carrier C h)
        R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  have hYE : characterField (fun y => (Y y : ℂ)) ≤ E := by
    rw [E6OriginalCarrierFieldsR38.carrier_field C h beta Y
      (Units.map cyclotomicClosure.subtype.toMonoidHom t) hYB hYh]
    apply sup_le (hbetaK.trans hKE)
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact htE
  have hfix : ∀ z : cyclotomicClosure, (z : ℂ) ∈ K → tau.val z = z := by
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ tau.val).mp tau.property z
      ((IntermediateField.mem_restrict (hKE.trans hE) z).mpr hz)
  have hfirst := E6LowerReturnComparisonR38.twisted_lower_return D C hCD phi h hh beta t Y
    hYB hYh K hbetaK tau.val hfix
    (CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau) hphase
  have hall := all_coefficient_returns D theta X K E hKE hE htheta hA
    (carrier C h) Y hX hYE tau hgen hfirst
  intro sigma
  exact CyclicNormCommonReturn.commonReturn D theta X K (hKE.trans hE) htheta hA R hR
    (carrier C h) Y sigma (hall sigma)

end Feit.E6ZeroCommonReturnR55
