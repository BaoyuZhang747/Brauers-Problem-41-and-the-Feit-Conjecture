import Feit.E8CubicOriginalRestrictionPhaseR51
import Feit.E8CubicOriginalFiniteBrauerReturnR51

/-! The original cyclic three-part restriction in the Brauer support argument.
Use the SAME X restricted to T=N join <g^t>, with its actual modular model
and only a single prescribed finite root modulus.
The native restriction phase is alpha^t,b^t. Triviality there and coprimality
recover the original b, without replacing the character or its phase. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalFinitePowerBrauerR51

open CyclicNormExtensionReturns CyclotomicKummerCocycle E8CubicOriginalPhaseR51
open E8CubicOriginalRestrictionPhaseR51 E8CubicOriginalFiniteBrauerReturnR51
open NumberField NumberFieldModularSystem

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A) (t : ℕ)

local notation "T" => powerCarrier N g t
local notation "NT" => N.subgroupOf T
local notation "thetaT" => CharacterExtensions.normalCharacter N theta T (le_sup_left : N ≤ T)
local notation "XT" => CharacterExtensions.restriction N theta T (le_sup_left : N ≤ T) X

/-- The actual restriction fixes the SAME original cubic residual b at this
inertia element, because the restriction exponent is prime to three. -/
theorem original_residual_trivial_via_finite_power_restriction
    (ht : Nat.Coprime 3 t) (hT : BrauerRealisationInput T)
    (alpha : cyclotomicClosureˣ) (k : ℕ) (halpha : alpha ^ (3 ^ k) = 1)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ delta, b delta ^ 3 = 1)
    (hphase : ∀ delta, scalarReturn N theta X K hK htheta hA g delta =
      ratio alpha delta.val * b delta)
    (ell : ℕ) (hell : ell.Prime) (hellthree : ¬ell ∣ 3)
    (R : FiniteCyclotomicRealisation (XT).val.realization)
    (P : Ideal (𝓞 R.field)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hell))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    {V : Type} [AddCommGroup V] [Module E V]
    (rho : Representation E NT V) [Representation.IsIrreducible rho]
    (hinv : ∀ a : T, Nonempty (Representation.Equiv rho
      (NormalRepresentationInertia.conjugate NT rho a)))
    (hmult : ¬3 ∣ ModularCoefficientHom.coefficient NT rho
      (L.splittingReduction (residueField R.field P) E))
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (d : ℕ) (hindex : ordCompl[ell] R.index ∣ d) (halphad : 3 ^ k ∣ d)
    (hfix : ∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) :
    Irr.galoisConjugate hT sigma.val (XT).val = (XT).val ∧ b sigma = 1 := by
  have hgen := original_power_quotient_generator N g t
  letI : IsCyclic (T ⧸ NT) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨QuotientGroup.mk' NT (powerGenerator N g t), eq_top_iff.mpr (fun q _ => hgen q)⟩
  have hthetaT : (thetaT).field ≤ K := by
    simpa only [CharacterExtensions.normalCharacter_field] using htheta
  have halphat : (alpha ^ t) ^ (3 ^ k) = 1 := by
    rw [← pow_mul, Nat.mul_comm t (3 ^ k), pow_mul, halpha, one_pow]
  have hbt : ∀ delta, (b ^ t) delta ^ 3 = 1 := by
    intro delta
    rw [MonoidHom.pow_apply, ← pow_mul, Nat.mul_comm t 3, pow_mul, hb delta, one_pow]
  have hphaseT := original_restriction_phase_power N theta X K hK htheta hA
    T (show N ≤ T from le_sup_left) hT hthetaT g t
    (show g ^ t ∈ T from
      (show Subgroup.zpowers (g ^ t) ≤ T from le_sup_right) (Subgroup.mem_zpowers _))
    alpha b hphase
  obtain ⟨hline, hXT, hbtone⟩ := original_finite_inertia_return_trivial
    NT thetaT XT K hK hthetaT hT (powerGenerator N g t) hgen
    (alpha ^ t) k halphat (b ^ t) hbt hphaseT ell hell hellthree R P E hL L
      rho hinv hmult sigma d hindex halphad hfix
  refine ⟨hXT, ?_⟩
  exact (pow_eq_one_iff_of_coprime ht).mp
    ⟨hb sigma, by simpa only [MonoidHom.pow_apply] using hbtone⟩

end Feit.E8CubicOriginalFinitePowerBrauerR51
