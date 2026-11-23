import Feit.E6ZeroCommonReturnR55

/-! Expose the literal SAME-Y field and single-generator coefficient
identity used by the ZERO cover assembly. These are original compositions
of the retained carrier-field and lower-return APIs, not extra outcomes
assumed of a chosen character. ConstructedLine supplies the displayed
base/graph/lift values of this same Y. No new line is selected here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroLineReturnInputsR55
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]
    (D : Subgroup A) [D.Normal] (theta : Irr D) (X : CharacterExtensions D theta)
    (K E : IntermediateField ℚ ℂ)
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)

theorem split_line_inputs (C : Subgroup A) (hCD : C ≤ D)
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
    (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D gamma) = 1) :
    characterField (fun y => (Y y : ℂ)) ≤ E ∧
      LinearCharacterGalois.coefficient tau.val Y =
        ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau).comp
          ((QuotientGroup.mk' D).comp (carrier (carrier C gamma) h).subtype)) * Y := by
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
  exact ⟨hYE, hfirst⟩

theorem twisted_line_inputs (C : Subgroup A) (hCD : C ≤ D)
    (phi h : A) (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (t : cyclotomicClosureˣ) (Y : carrier C h →* ℂˣ)
    (hYB : ∀ c : C, Y (Subgroup.inclusion (le_carrier C h) c) = beta c)
    (hYh : Y (generator C h) = Units.map cyclotomicClosure.subtype.toMonoidHom t)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val) :
    characterField (fun y => (Y y : ℂ)) ≤ E ∧
      LinearCharacterGalois.coefficient tau.val Y =
        ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau).comp
          ((QuotientGroup.mk' D).comp (carrier C h).subtype)) * Y := by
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
  exact ⟨hYE, hfirst⟩

end Feit.E6ZeroLineReturnInputsR55
