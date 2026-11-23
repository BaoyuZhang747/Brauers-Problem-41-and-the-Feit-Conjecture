import Feit.E6ZeroCommonReturnR55
import Feit.E6OriginalBaseLineR38
import Feit.E7DiagonalNormalizedCarrierLineR38

/-! Original oriented ZERO lower line and its common returns. The SAME
transported lambda is extended trivially across the actual diagonal factor.
The nonpure lift only normalizes that factor. Its actual period and cprime
power construct ONE Y, used unchanged by the retained all-coefficient return
comparison. No lower Y, base line, lower field or common-return conclusion is
supplied. Actual Delta/L geometry, same-X phase and cover/actor applicability
remain internal upstream obligations, not new published background. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedLineReturnsR57
open CyclicNormCarrier

/-- The actual L-Delta base and nonpure lift construct the one lower line
whose values and common returns match this prescribed upper representation. -/
theorem exists_same_line_and_returns
    {A : Type*} [Group A] [Finite A]
    (D : Subgroup A) [D.Normal] (theta : Irr D) (X : CharacterExtensions D theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (L Delta : Subgroup A) (hLD : L ≤ D) (hDeltaD : Delta ≤ D)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hdisjoint : L ⊓ Delta = ⊥)
    (phi h : A) (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (hhL : h ∈ Subgroup.centralizer (L : Set A))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set A))
    (f : ℕ) (hperiod : period D h = f) (c : L) (hpower : h ^ f = (c : A))
    (lambda : L →* ℂˣ) (t : cyclotomicClosureˣ)
    (htpower : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ f = lambda c)
    (hlambdaK : characterField (fun l => (lambda l : ℂ)) ≤ K)
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val) :
    carrier (L ⊔ Delta) h ⊓ D = L ⊔ Delta ∧
      ∃ beta : (L ⊔ Delta : Subgroup A) →* ℂˣ,
        (∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lambda l) ∧
        (∀ d : Delta, beta (Subgroup.inclusion le_sup_right d) = 1) ∧
        characterField (fun x => (beta x : ℂ)) = characterField (fun l => (lambda l : ℂ)) ∧
        ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
          (∀ c : (L ⊔ Delta : Subgroup A),
            Y (Subgroup.inclusion (le_carrier (L ⊔ Delta) h) c) = beta c) ∧
          Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom t ∧
          ∀ sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
            Nonempty (CyclotomicCommonReturn D (carrier (L ⊔ Delta) h)
              R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  obtain ⟨beta,hL,hDelta,hfield⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Delta hc hdisjoint lambda
  have hinv := E6OriginalBaseLineR38.invariant L Delta hc h hhL hhDelta
    lambda beta hL hDelta
  have hCD : L ⊔ Delta ≤ D := sup_le hLD hDeltaD
  have hp : h ^ period D h ∈ L ⊔ Delta := by
    rw [hperiod,hpower]
    exact (show L ≤ L ⊔ Delta from le_sup_left) c.property
  have hcC : (⟨h ^ period D h,hp⟩ : (L ⊔ Delta : Subgroup A)) =
      Subgroup.inclusion le_sup_left c := by
    apply Subtype.ext
    exact (congrArg (fun n : ℕ => h ^ n) hperiod).trans hpower
  have htperiod : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period D h =
      beta ⟨h ^ period D h,hp⟩ := by
    calc
      (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period D h =
          (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ f :=
        congrArg (fun n : ℕ => (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ n) hperiod
      _ = lambda c := htpower
      _ = beta (Subgroup.inclusion le_sup_left c) := (hL c).symm
      _ = beta ⟨h ^ period D h,hp⟩ := congrArg beta hcC.symm
  obtain ⟨hinter,Y,hYB,hYh⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line
    D (L ⊔ Delta) h hCD hinv.1 hp beta
    (Units.map cyclotomicClosure.subtype.toMonoidHom t) hinv.2 htperiod
  have hbetaK : characterField (fun x => (beta x : ℂ)) ≤ K := by
    rw [hfield]
    exact hlambdaK
  refine ⟨hinter,beta,hL,hDelta,hfield,Y,hYB,hYh,?_⟩
  exact E6ZeroCommonReturnR55.twisted_common_returns D theta X K E hKE hE htheta hA
    R hR (L ⊔ Delta) hCD phi h hh beta t Y hYB hYh hbetaK hX htE tau hgen hphase

end Feit.E6ZeroOrientedLineReturnsR57
