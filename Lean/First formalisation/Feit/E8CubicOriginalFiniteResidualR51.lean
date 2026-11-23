import Feit.E8CubicOriginalPhaseR51
import Feit.CyclicNormGaloisRestriction
import Feit.LocalGlobalCyclotomicAmbient

/-! Finite factorization of the SAME residual cubic character. A finite
normal field containing the original X values and the same alpha kills the
restriction kernel. The residual therefore descends through literal finite
Galois restriction; no continuity or residual-factorization outcome is an
input. The common cyclotomic field itself is already constructed by
LocalGlobalCyclotomicAmbient.chooseAmbient. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalFiniteResidualR51
open CyclicNormGaloisRestriction CyclicNormExtensionReturns
  E8CubicOriginalPhaseR51 CyclotomicKummerCocycle

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E] [FiniteDimensional ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A) (g : A)
    (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup →*
      cyclotomicClosureˣ)
    (hfactor : ∀ sigma,
      scalarReturn N theta X K (hKE.trans hE) htheta hA g sigma =
        ratio alpha sigma.val * b sigma)
    (hX : X.val.field ≤ E) (halpha : ((alpha : cyclotomicClosure) : ℂ) ∈ E)

include hfactor hX halpha in
theorem original_residual_trivial_on_restriction_kernel
    (sigma : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hsigma : restriction K E hKE hE sigma = 1) : b sigma = 1 := by
  have hfixed := (restriction_eq_one_iff K E hKE hE sigma).mp hsigma
  have hline : returnLine N theta X K (hKE.trans hE) htheta hA sigma = 1 :=
    returnLine_eq_one_of_fixed N theta X K (hKE.trans hE) htheta hA sigma
      (fun z hz => hfixed z (hX hz))
  have hscalar : scalarReturn N theta X K (hKE.trans hE) htheta hA g sigma = 1 := by
    apply Units.ext
    apply Subtype.ext
    simp only [scalarReturn, LinearCharacterGalois.closure_coe, hline,
      MonoidHom.one_apply, Units.val_one, IntermediateField.coe_one]
  have hratio : ratio alpha sigma.val = 1 := by
    apply Units.ext
    rw [ratio_val, hfixed (alpha : cyclotomicClosure) halpha,
      div_self alpha.ne_zero, Units.val_one]
  have he := hfactor sigma
  rw [hscalar, hratio, one_mul] at he
  exact he.symm

include hfactor hX halpha in
/-- This is the literal finite Galois residual, obtained from the original
X/alpha and the already proved cubic residual. -/
theorem exists_original_finite_residual (hcube : ∀ sigma, b sigma ^ 3 = 1) :
    ∃ bE : (IntermediateField.restrict hKE).fixingSubgroup →* cyclotomicClosureˣ,
      bE.comp (restriction K E hKE hE) = b ∧ ∀ delta, bE delta ^ 3 = 1 := by
  let pi := restriction K E hKE hE
  have hpi : Function.Surjective pi := restriction_surjective K E hKE hE
  have hker : pi.ker ≤ b.ker := by
    intro sigma hsigma
    exact original_residual_trivial_on_restriction_kernel
      N theta X K E hKE hE htheta hA g alpha b hfactor hX halpha sigma hsigma
  let bE := pi.liftOfSurjective hpi ⟨b, hker⟩
  have hbar (sigma) : bE (pi sigma) = b sigma :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨bE, ?_, ?_⟩
  · exact MonoidHom.ext hbar
  · intro delta
    obtain ⟨sigma, rfl⟩ := hpi delta
    rw [hbar]
    exact hcube sigma

/-- For the actual finite residual, any local kernel whose order is prime
to three is killed. Applied to principal units, this removes higher prime
powers without assuming a squarefree conductor. -/
theorem cubic_residual_kills_coprime_subgroup
    {Gamma : Type*} [Group Gamma] (residual : Gamma →* cyclotomicClosureˣ)
    (hcube : ∀ sigma, residual sigma ^ 3 = 1)
    (H : Subgroup Gamma) [Finite H] (hcard : Nat.Coprime 3 (Nat.card H)) :
    H ≤ residual.ker := by
  intro sigma hsigma
  have hpower : residual sigma ^ Nat.card H = 1 := by
    have he := congrArg (residual.comp H.subtype)
      (pow_card_eq_one' (x := (⟨sigma, hsigma⟩ : H)))
    simpa only [map_pow, map_one, MonoidHom.comp_apply, Subgroup.coe_subtype] using he
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcard
    (orderOf_dvd_of_pow_eq_one (hcube sigma)) (orderOf_dvd_of_pow_eq_one hpower))

end Feit.E8CubicOriginalFiniteResidualR51
