import Feit.GaloisCompositum

/-!
# The matched-pair field inclusion follows from the upper returns

In `red:matched-pair`, clause (ii)'s inclusion `ℚ(θ) ≤ ℚ(α)` follows
from the upper half of clause (iv), together with the assertion that the
restriction of `R` affords `θ`. The return character is defined on `Ω/N`,
so it is trivial on `N`. Every closure automorphism fixing `ℚ(α)` therefore
fixes `θ`, and the checked Galois compositum theorem gives the inclusion.

The statements below take raw representations and return equations. They do
not take a matched-pair packet, a field-inclusion premise, or the desired
inclusion in a hypothesis. This establishes a harmless logical redundancy,
not an error: retaining the inclusion can still make the definition clearer.
-/

noncomputable section

namespace Feit

universe u

section UpperReturn

variable {Ω : Type u} [Group Ω] [Finite Ω]
  (N : Subgroup Ω) [N.Normal]
  (theta : OrdinaryIrreducibleCharacter N) {r : ℕ}
  (R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure))

/-- A literal upper return by a quotient character fixes the prescribed
ordinary character on the normal subgroup. No lower field is used here. -/
theorem theta_fixed_of_quotient_upper_return
    (upper_affords : ∀ n : N, (R.character (n : Ω) : ℂ) = theta.character n)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : Ω ⧸ N →* cyclotomicClosureˣ)
    (T : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
    (hreturn : ∀ ω : Ω,
      (T : Matrix (Fin r) (Fin r) cyclotomicClosure) *
          (cyclotomicRepresentationMatrix R ω).map σ =
        (a (QuotientGroup.mk' N ω) : cyclotomicClosure) •
          cyclotomicRepresentationMatrix R ω *
            (T : Matrix (Fin r) (Fin r) cyclotomicClosure)) (n : N) :
    σ (theta.closureCharacter n) = theta.closureCharacter n := by
  have htrace := coefficient_trace_return σ.toRingEquiv T
    (a (QuotientGroup.mk' N (n : Ω)) : cyclotomicClosure)
    (cyclotomicRepresentationMatrix R (n : Ω)) (hreturn (n : Ω))
  have hquot : QuotientGroup.mk' N (n : Ω) = 1 :=
    (QuotientGroup.eq_one_iff (n : Ω)).mpr n.property
  have hafford : R.character (n : Ω) = theta.closureCharacter n :=
    Subtype.ext (upper_affords n)
  simpa only [cyclotomicRepresentationMatrix_trace, AlgEquiv.coe_ringEquiv,
    hquot, map_one, Units.val_one, one_mul, hafford] using htrace

/-- The field inclusion follows from raw upper returns for every coefficient
automorphism fixing the lower ordinary character field. The lower character
may be on any finite group, and no representation of it is needed for this implication. -/
theorem field_le_of_all_quotient_upper_returns
    {M : Type u} [Group M] [Finite M] (alpha : OrdinaryIrreducibleCharacter M)
    (upper_affords : ∀ n : N, (R.character (n : Ω) : ℂ) = theta.character n)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure alpha.field σ →
      ∃ a : Ω ⧸ N →* cyclotomicClosureˣ,
        ∃ T : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ,
          ∀ ω : Ω,
            (T : Matrix (Fin r) (Fin r) cyclotomicClosure) *
                (cyclotomicRepresentationMatrix R ω).map σ =
              (a (QuotientGroup.mk' N ω) : cyclotomicClosure) •
                cyclotomicRepresentationMatrix R ω *
                  (T : Matrix (Fin r) (Fin r) cyclotomicClosure)) :
    theta.field ≤ alpha.field := by
  have hjoin : alpha.field = alpha.field ⊔ theta.field := by
    apply OrdinaryIrreducibleCharacter.field_compositum_of_relative_fixedness
      theta alpha alpha le_rfl
    intro σ hσ
    obtain ⟨a, T, hreturn⟩ := returns σ hσ
    have htheta : ∀ n, σ (theta.closureCharacter n) = theta.closureCharacter n :=
      theta_fixed_of_quotient_upper_return N theta R upper_affords σ a T hreturn
    have halpha := (alpha.fixes_field_iff_fixes_closureCharacter σ).mp hσ
    exact ⟨fun _ => halpha, fun _ => htheta⟩
  exact le_sup_right.trans hjoin.ge

end UpperReturn

/-- The exact simultaneous-return formulation of clause (iv) implies the
field inclusion listed in clause (ii). `CyclotomicCommonReturn` contains only
the quotient character and actual intertwiners, not any field-inclusion premise. -/
theorem matched_field_inclusion_of_common_returns
    {Ω : Type u} [Group Ω] [Finite Ω]
    (N H : Subgroup Ω) [N.Normal]
    (theta : OrdinaryIrreducibleCharacter N)
    (alpha : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup Ω)) {r s : ℕ}
    (R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure))
    (S : Representation cyclotomicClosure H (Fin s → cyclotomicClosure))
    (upper_affords : ∀ n : N, (R.character (n : Ω) : ℂ) = theta.character n)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure alpha.field σ →
        Nonempty (CyclotomicCommonReturn N H R S σ)) :
    theta.field ≤ alpha.field := by
  apply field_le_of_all_quotient_upper_returns N theta R alpha upper_affords
  intro σ hσ
  obtain ⟨P⟩ := returns σ hσ
  exact ⟨P.returnCharacter, P.upperConjugator, P.upper_return⟩

end Feit
