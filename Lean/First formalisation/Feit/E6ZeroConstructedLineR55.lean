import Feit.E6ZeroCommonReturnR55
import Feit.E6OriginalSplitLineR38
import Feit.E6OriginalTwistedLineR38

/-! Original ZERO EZ6-5/6: construct ONE lower line from the actual power
relations, then apply the all-coefficient return comparison to that same
line. No Y, lower field containment, or common return is supplied as an
outcome input. The phase is the preceding same-X generator-phase output;
the actual carrier geometry and prescribed power value remain internal
original population data. The twisted h^f=cprime*gamma is retained. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroConstructedLineR55
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]
    (D : Subgroup A) [D.Normal] (theta : Irr D) (X : CharacterExtensions D theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)

include hR in
/-- The two actual split cyclic extensions produce the SAME Y used in
every common return, with its graph value derived to be one. -/
theorem split_line_and_returns (D0 C : Subgroup A) [D0.Normal]
    (hDD0 : D ≤ D0) (hCD : C ≤ D) (gamma phi h : A) (f : ℕ)
    (hgammaD0 : gamma ∈ D0)
    (hgn : gamma ∈ Subgroup.normalizer (C : Set A))
    (hhn : h ∈ Subgroup.normalizer (C : Set A)) (hcomm : Commute h gamma)
    (hperiodGamma : period D gamma = 2) (hgamma2 : gamma ^ 2 = 1)
    (hperiodH : period D0 h = f) (c : C) (hpower : h ^ f = (c : A))
    {F Gamma : Type*} [Group F] [Group Gamma]
    (e : A ⧸ D ≃* F × Gamma) (g : Gamma)
    (hgamma : e (QuotientGroup.mk' D gamma) = (1, g))
    (hg : Subgroup.zpowers g = ⊤)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (t : cyclotomicClosureˣ)
    (htpower : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ f = beta c)
    (hgammaInv : ∀ x : C, ∀ hx : gamma * (x : A) * gamma⁻¹ ∈ C,
      beta ⟨gamma * (x : A) * gamma⁻¹, hx⟩ = beta x)
    (hhInv : ∀ x : C, ∀ hx : h * (x : A) * h⁻¹ ∈ C,
      beta ⟨h * (x : A) * h⁻¹, hx⟩ = beta x)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val)
    (hgraph : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D gamma) = 1) :
    carrier (carrier C gamma) h ⊓ D = C ∧
      ∃ beta0 : carrier C gamma →* ℂˣ,
        (∀ c : C, beta0 (Subgroup.inclusion (le_carrier C gamma) c) = beta c) ∧
        beta0 (generator C gamma) = 1 ∧
        ∃ Y : carrier (carrier C gamma) h →* ℂˣ,
          (∀ c : carrier C gamma,
            Y (Subgroup.inclusion (le_carrier (carrier C gamma) h) c) = beta0 c) ∧
          Y (generator (carrier C gamma) h) = Units.map cyclotomicClosure.subtype.toMonoidHom t ∧
          ∀ sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
            Nonempty (CyclotomicCommonReturn D (carrier (carrier C gamma) h)
              R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  obtain ⟨hinter, beta0, hbeta0, hbetaGamma, Y, hYB, hYh⟩ :=
    E6OriginalSplitLineR38.split_line D D0 C hDD0 hCD gamma h f hgammaD0
      hgn hhn hcomm hperiodGamma hgamma2 hperiodH c hpower beta 1
      (Units.map cyclotomicClosure.subtype.toMonoidHom t) (one_pow 2)
      htpower hgammaInv hhInv
  refine ⟨hinter, beta0, hbeta0, hbetaGamma, Y, hYB, hYh, ?_⟩
  exact E6ZeroCommonReturnR55.split_common_returns D theta X K E hKE hE htheta hA R hR
    C hCD e gamma phi h g hgamma hg hh beta beta0 hbeta0 hbetaGamma t Y hYB hYh
    hbetaK hX htE tau hgen hphase hgraph

include hR in
/-- The actual twisted power constructs the line and forces its graph
value to one; the common return then uses this identical Y. -/
theorem twisted_line_and_returns (C : Subgroup A) (hCD : C ≤ D)
    (phi h gamma : A) (f : ℕ) (c : C)
    (hn : h ∈ Subgroup.normalizer (C : Set A))
    (hgamma2 : gamma ^ 2 = 1) (hc : Commute (c : A) gamma)
    (hperiod : period D h = 2 * f) (hpower : h ^ f = (c : A) * gamma)
    (hh : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (beta : C →* ℂˣ) (t : cyclotomicClosureˣ)
    (hinv : ∀ x : C, ∀ hx : h * (x : A) * h⁻¹ ∈ C,
      beta ⟨h * (x : A) * h⁻¹, hx⟩ = beta x)
    (htpower : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ f = beta c)
    (hbetaK : characterField (fun c => (beta c : ℂ)) ≤ K)
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau
      (QuotientGroup.mk' D phi) = CyclotomicKummerCocycle.complexRatio t tau.val) :
    carrier C h ⊓ D = C ∧
      ∃ hgamma : gamma ∈ carrier C h,
      ∃ Y : carrier C h →* ℂˣ,
        (∀ c : C, Y (Subgroup.inclusion (le_carrier C h) c) = beta c) ∧
        Y (generator C h) = Units.map cyclotomicClosure.subtype.toMonoidHom t ∧
        Y ⟨gamma, hgamma⟩ = 1 ∧
        ∀ sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
          Nonempty (CyclotomicCommonReturn D (carrier C h)
            R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  have ht2 : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ (2 * f) =
      (beta c) ^ 2 := by
    rw [Nat.mul_comm 2 f, pow_mul, htpower]
  obtain ⟨hinter, hgamma, Y, hYB, hYh, hYgamma⟩ :=
    E6OriginalTwistedLineR38.twisted_line D C hCD h gamma f c hn hgamma2 hc hperiod
      hpower beta (Units.map cyclotomicClosure.subtype.toMonoidHom t) hinv ht2
  have hYgammaOne : Y ⟨gamma, hgamma⟩ = 1 := by
    rw [hYgamma, htpower, div_self']
  refine ⟨hinter, hgamma, Y, hYB, hYh, hYgammaOne, ?_⟩
  exact E6ZeroCommonReturnR55.twisted_common_returns D theta X K E hKE hE htheta hA R hR
    C hCD phi h hh beta t Y hYB hYh hbetaK hX htE tau hgen hphase

end Feit.E6ZeroConstructedLineR55
