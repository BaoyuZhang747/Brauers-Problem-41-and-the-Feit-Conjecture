import Feit.E8CubicOriginalRestrictionPhaseR51
import Feit.E8CubicOriginalFinitePowerBrauerR51
import Feit.E8CubicOriginalDefectZeroReductionR51

/-! Original conductor support forces divisibility of the SAME codegree.
The finite conductor witness is a native input, while Navarro's universal
defect-zero theorem supplies simplicity only for the SAME actual normal
reduction. Invariance and coefficient1 are derived from its ambient module.
No desired support or trivial-return conclusion is a source assumption. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalBrauerSupportR51

open CyclicNormExtensionReturns CyclotomicKummerCocycle E8CubicOriginalPhaseR51
open E8CubicOriginalRestrictionPhaseR51 E8CubicOriginalFinitePowerBrauerR51
open E8CubicOriginalDefectZeroReductionR51
open NumberField NumberFieldModularSystem

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A) (t : ℕ)

local notation "T" => powerCarrier N g t
local notation "NT" => N.subgroupOf T
local notation "thetaT" => CharacterExtensions.normalCharacter N theta T (le_sup_left : N ≤ T)
local notation "XT" => CharacterExtensions.restriction N theta T (le_sup_left : N ≤ T) X

/-- A prime in the original residual modulus divides the actual codegree.
Only a finite witness fixing a chosen prime-to-ell root modulus is used. -/
theorem original_support_prime_divides_codegree
    (ht : Nat.Coprime 3 t) (hT : BrauerRealisationInput T)
    (alpha : cyclotomicClosureˣ) (k : ℕ) (halpha : alpha ^ (3 ^ k) = 1)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ delta, b delta ^ 3 = 1)
    (hphase : ∀ delta, scalarReturn N theta X K hK htheta hA g delta =
      ratio alpha delta.val * b delta)
    (m0 C : ℕ) (hC : C ≠ 0) (hsize : Nat.card N = theta.degree * C)
    (ell : ℕ) (hell : ell.Prime) (hellthree : ¬ell ∣ 3) (hellm : ell ∣ m0)
    (hwitness : ∀ l : ℕ, l.Prime → l ∣ m0 → ∀ d : ℕ, l.Coprime d →
      ∃ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        (∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) ∧ b sigma ≠ 1)
    (R : FiniteCyclotomicRealisation (XT).val.realization)
    (P : Ideal (𝓞 R.field)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hell))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (hdefect : (Nat.card N).factorization ell = theta.degree.factorization ell →
      Representation.IsIrreducible
        ((L.splittingReduction (residueField R.field P) E).comp (NT).subtype)) :
    ell ∣ C := by
  by_contra hellC
  have hval := original_defect_zero_factorization (Nat.card N) theta.degree C ell
    theta.degree_pos.ne' hC hsize hellC
  let tau := L.splittingReduction (residueField R.field P) E
  let rho := tau.comp (NT).subtype
  letI : Representation.IsIrreducible rho := hdefect hval
  have hinv : ∀ a : T, Nonempty (Representation.Equiv rho
      (NormalRepresentationInertia.conjugate NT rho a)) :=
    fun a => ⟨original_normal_conjugate NT tau a⟩
  have hmult : ¬3 ∣ ModularCoefficientHom.coefficient NT rho tau := by
    rw [original_simple_coefficient NT tau]
    norm_num
  let d := ordCompl[ell] R.index * 3 ^ k
  have hcop : ell.Coprime d :=
    (Nat.coprime_ordCompl hell R.index_pos.ne').mul_right
      ((hell.coprime_iff_not_dvd.mpr hellthree).pow_right k)
  obtain ⟨sigma, hfix, hnontrivial⟩ := hwitness ell hell hellm d hcop
  have hfixed := original_residual_trivial_via_finite_power_restriction
    N theta X K hK htheta hA g t ht hT alpha k halpha b hb hphase
    ell hell hellthree R P E hL L rho hinv hmult sigma d
      (dvd_mul_right _ _) (dvd_mul_left _ _) hfix
  exact hnontrivial hfixed.2

end Feit.E8CubicOriginalBrauerSupportR51
