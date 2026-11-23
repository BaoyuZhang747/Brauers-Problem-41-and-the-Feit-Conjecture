import Feit.B3CentralTwistPairR44

/-! Bind the rational GSpin restriction to the actual B3 character rho
and its actual diagonal image. Diagonal noninvariance proves distinctness,
and the literal Spin subgroup equivalence preserves the same value field.
No alternate pair or quadratic field is selected. The chosen GSpin trace
restriction and canonical quotient-twist application remain precise inputs. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3OriginalPairedQuadraticR44

variable {N H : Type*} [Group N] [Finite N] [Group H] [Finite H]
    (rho : OrdinaryIrreducibleCharacter N) (delta : MulAut N)
    (M : Subgroup H) [M.Normal] (e : N ≃* M)

theorem finrank_le_two
    (hdiagonal : ¬ ∀ n, rho.character (delta n) = rho.character n)
    (Theta : Irr H)
    (hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (e.symm n) + rho.character (delta (e.symm n)))
    (htwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ nu : H ⧸ M →* ℂˣ, ∀ a : H,
        (sigma (Theta.closureValue a) : ℂ) =
          (nu (QuotientGroup.mk' M a) : ℂ) * Theta a)
    (hM : BrauerRealisationInput M) :
    Module.finrank ℚ rho.field ≤ 2 := by
  let chi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv e.symm)
  let psi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv (e.symm.trans delta))
  have hne : chi ≠ psi := by
    intro he
    apply hdiagonal
    intro n
    have hv := congrArg (fun z : Irr M => z (e n)) he
    change rho.character (e.symm (e n)) =
      rho.character (delta (e.symm (e n))) at hv
    simpa only [e.symm_apply_apply] using hv.symm
  have hres : ∀ n : M, Theta (n : H) = chi n + psi n := hrestriction
  have hq := B3CentralTwistPairR44.finrank_le_two
    M Theta chi psi hres htwist hM hne
  have hf : chi.field = rho.field := by
    change (rho.pullbackOfEquiv e.symm).field = rho.field
    exact rho.pullback_field e.symm.toMonoidHom e.symm.surjective
  exact Eq.mp (congrArg (fun L : IntermediateField ℚ ℂ => Module.finrank ℚ L ≤ 2) hf) hq

end Feit.B3OriginalPairedQuadraticR44
