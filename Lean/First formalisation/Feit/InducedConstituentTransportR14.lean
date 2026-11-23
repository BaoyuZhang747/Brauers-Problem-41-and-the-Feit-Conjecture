import Feit.InductionTransport
import Feit.VirtualFiberProductTransport

/-! Actual induced constituents under transport of the acting finite group.
The field automorphism of a pinned finite group acts here on the group domain,
not on complex coefficients. No Gamma or degree-ratio invariance is assumed. -/

noncomputable section
namespace Feit.InducedConstituentTransportR14
open VirtualFiberProduct

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

def UnequalDegreeConstituents (f : G → ℂ) : Prop :=
  ∃ χ ψ : Irr G, χ.degree ≠ ψ.degree ∧
    characterInnerProduct (χ : G → ℂ) f ≠ 0 ∧
    characterInnerProduct (ψ : G → ℂ) f ≠ 0

theorem pairing_pullbackIrr (e : G ≃* H) (χ : Irr H) (f : H → ℂ) :
    characterInnerProduct (pullbackIrr e χ : G → ℂ) (fun x => f (e x)) =
      characterInnerProduct (χ : H → ℂ) f := by
  have hχ : (pullbackIrr e χ : G → ℂ) = fun x => χ (e x) :=
    funext (pullbackIrr_apply e χ)
  rw [hχ]
  exact pairing_comp_equiv e (χ : H → ℂ) f

theorem unequal_comp_equiv (e : G ≃* H) (f : H → ℂ) :
    UnequalDegreeConstituents (fun x => f (e x)) ↔ UnequalDegreeConstituents f := by
  constructor
  · rintro ⟨χ, ψ, hdeg, hχ, hψ⟩
    refine ⟨pullbackIrr e.symm χ, pullbackIrr e.symm ψ, ?_, ?_, ?_⟩
    · simpa only [pullbackIrr_degree] using hdeg
    · have hp : characterInnerProduct (pullbackIrr e.symm χ : H → ℂ) f =
          characterInnerProduct (χ : G → ℂ) (fun x => f (e x)) := by
        simpa only [MulEquiv.apply_symm_apply] using
          pairing_pullbackIrr e.symm χ (fun x => f (e x))
      exact fun hz => hχ (hp.symm.trans hz)
    · have hp : characterInnerProduct (pullbackIrr e.symm ψ : H → ℂ) f =
          characterInnerProduct (ψ : G → ℂ) (fun x => f (e x)) := by
        simpa only [MulEquiv.apply_symm_apply] using
          pairing_pullbackIrr e.symm ψ (fun x => f (e x))
      exact fun hz => hψ (hp.symm.trans hz)
  · rintro ⟨χ, ψ, hdeg, hχ, hψ⟩
    refine ⟨pullbackIrr e χ, pullbackIrr e ψ, ?_, ?_, ?_⟩
    · simpa only [pullbackIrr_degree] using hdeg
    · exact fun hz => hχ ((pairing_pullbackIrr e χ f).symm.trans hz)
    · exact fun hz => hψ ((pairing_pullbackIrr e ψ f).symm.trans hz)

variable (e : G ≃* H) (P : Subgroup G) (Q : Subgroup H)
  (he : ∀ x : G, e x ∈ Q ↔ x ∈ P) (ψ : P → ℂ)

theorem induced_eq_pullback :
    inducedCharacterFunction P ψ = fun x => inducedCharacterFunction Q
      (fun q => ψ ((InductionTransport.subgroupEquiv e P Q he).symm q)) (e x) := by
  funext x
  simpa only [MulEquiv.symm_apply_apply] using
    InductionTransport.induced e P Q he
      (fun q => ψ ((InductionTransport.subgroupEquiv e P Q he).symm q)) x

theorem induced_pairing (χ : Irr H) :
    characterInnerProduct (pullbackIrr e χ : G → ℂ) (inducedCharacterFunction P ψ) =
      characterInnerProduct (χ : H → ℂ) (inducedCharacterFunction Q
        (fun q => ψ ((InductionTransport.subgroupEquiv e P Q he).symm q))) := by
  rw [induced_eq_pullback e P Q he ψ]
  exact pairing_pullbackIrr e χ _

theorem induced_constituent_pushforward (χ : Irr G) :
    (pullbackIrr e.symm χ).degree = χ.degree ∧
    characterInnerProduct (pullbackIrr e.symm χ : H → ℂ) (inducedCharacterFunction Q
      (fun q => ψ ((InductionTransport.subgroupEquiv e P Q he).symm q))) =
        characterInnerProduct (χ : G → ℂ) (inducedCharacterFunction P ψ) := by
  refine ⟨pullbackIrr_degree e.symm χ, ?_⟩
  have hc : pullbackIrr e (pullbackIrr e.symm χ) = χ := by
    apply Irr.ext
    intro x
    simp only [pullbackIrr_apply, MulEquiv.symm_apply_apply]
  have hp := induced_pairing e P Q he ψ (pullbackIrr e.symm χ)
  rw [hc] at hp
  exact hp.symm

theorem induced_unequal_iff :
    UnequalDegreeConstituents (inducedCharacterFunction P ψ) ↔
      UnequalDegreeConstituents (inducedCharacterFunction Q
        (fun q => ψ ((InductionTransport.subgroupEquiv e P Q he).symm q))) := by
  rw [induced_eq_pullback e P Q he ψ]
  exact unequal_comp_equiv e _

theorem automorphism_induced_unequal_iff (a : MulAut G) (P : Subgroup G)
    (hP : ∀ x : G, a x ∈ P ↔ x ∈ P) (ψ : P → ℂ) :
    UnequalDegreeConstituents (inducedCharacterFunction P ψ) ↔
      UnequalDegreeConstituents (inducedCharacterFunction P
        (fun p => ψ ((InductionTransport.subgroupEquiv a P P hP).symm p))) :=
  induced_unequal_iff a P P hP ψ

end Feit.InducedConstituentTransportR14
