import Feit.F4OriginalCoxeterLowerR30
import Feit.F4CoxeterMatchedPairR30

/-! The original equal-label F4 lower from the same fixed order-twelve element.
Its fourth power supplies the actual fixed C3. The existing cyclic lower and
trivial Lang carrier choose one faithful line and one extension before all
coefficient maps. The upper character is the same K3-valued extension supplied
by the separate native upper construction. No new small-group input is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualFixedThreeLowerR35
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open F4CoxeterCyclicLowerR30 F4OriginalCoxeterLowerR30
open scoped IsMulCommutative

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)

include A in
/-- The actual fixed C3 lower matches the same K3-valued upper on full Aut. -/
theorem matched_of_K3_upper
    (z12 : fixed sigma 1) (hz12 : orderOf z12 = 12)
    (chi : Irr (fixed sigma (2 * f)))
    (Z : Irr (Ambient (automorphism sigma (2 * f) hr)))
    (hZnormal : ∀ g : fixed sigma (2 * f), Z (SemidirectProduct.inl g) = chi g)
    (hZfield : Z.field ≤ cyclotomicField 3)
    (hBA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism sigma (2 * f) hr)),
      BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      chi.realization ⊤) := by
  let z3 : fixed sigma 1 := z12 ^ 4
  have hz3 : orderOf z3 = 3 := by
    change orderOf (z12 ^ 4) = 3
    rw [orderOf_pow' _ (by decide : (4 : ℕ) ≠ 0), hz12]
    norm_num
  let L0 := F4OriginalFixedEightR30.lower sigma z3
  let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z3
  letI : Finite L0 := originalFinite sigma z3 3 hz3 (by decide)
  have hcard : Nat.card L0 = 3 := original_card sigma z3 3 hz3
  obtain ⟨lambda, hb, _, _, _⟩ :=
    exists_faithful_value (G := L0) (1 : ℂ) (by simp) 0
  let ha := F4FixedCyclicLowerR29.trivialLang sigma (2 * f)
  let H := carrier sigma f hr L0 hL0 1 1 ha
  obtain ⟨Y, hY, _⟩ := (LangCarrierSourceR11.source_carrier
    sigma (2 * f) hr L0 hL0 1 1 ha A.order lambda 1 (by simp)).2
  have hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField (Nat.card L0)) tau →
      ∃ ell : Ambient (automorphism sigma (2 * f) hr) ⧸
          normal (automorphism sigma (2 * f) hr) →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism sigma (2 * f) hr)))) ∧
        (ell (CyclicAutomorphismAmbient.generator (automorphism sigma (2 * f) hr)) : ℂ) =
          ((tau ((1 : cyclotomicClosureˣ) : cyclotomicClosure) /
            (1 : cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) := by
    intro tau hfix
    have hfix3 : FixesFieldInCyclotomicClosure (cyclotomicField 3) tau := by
      simpa only [hcard] using hfix
    have hfixZ : FixesFieldInCyclotomicClosure Z.field tau :=
      fun c hc => hfix3 c (hZfield hc)
    refine ⟨1, ?_, ?_⟩
    · simpa using (Irr.galoisConjugate_eq_self_iff hBA tau Z).mpr hfixZ
    · simp
  obtain ⟨P⟩ := F4CoxeterMatchedPairR30.matched_of_same_upper
    sigma f hr L0 hL0 1 1 ha A chi Z hZnormal lambda hb
    (1 : cyclotomicClosureˣ) Y hY.1 (by simpa using hY.2)
    (by rw [hcard]; decide) hBA (hBH H) hreturns
  exact ⟨{
    ambient := Ambient (automorphism sigma (2 * f) hr)
    normal := normal (automorphism sigma (2 * f) hr)
    lower := H
    normalEquiv := (normalEquiv (automorphism sigma (2 * f) hr)).symm
    actionGroup := conjugationImage (normal (automorphism sigma (2 * f) hr))
    pair := P
    action_image := G2OriginalFaithfulAmbientR28.action_image sigma f hr A
  }⟩

end Feit.F4EqualFixedThreeLowerR35
