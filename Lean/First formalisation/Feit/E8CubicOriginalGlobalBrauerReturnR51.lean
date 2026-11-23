import Feit.E8CubicOriginalInertiaResidualR51
import Feit.E8CubicOriginalGlobalInertiaR51

/-! The original global-inertia Brauer step for the SAME extension X and
SAME residual character b. Global root fixation supplies local inertia on the
actual finite realization; the original primary phase makes its return cubic.
The actual invariant normal modular constituent has multiplicity prime to 3.
No finite-inertia, cubic-return, or vanishing-residual conclusion is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalGlobalBrauerReturnR51

open CyclicNormExtensionReturns CyclotomicKummerCocycle
open E8CubicOriginalPhaseR51 E8CubicOriginalInertiaResidualR51
open NumberField NumberFieldModularSystem

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  [IsCyclic (A ⧸ N)] (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A)

/-- At every original prime-to-ell-root-fixing automorphism, the one prescribed
X is fixed and its one residual b is trivial, through its actual reduction. -/
theorem original_global_inertia_return_trivial
    (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))
    (alpha : cyclotomicClosureˣ) (k : ℕ) (halpha : alpha ^ (3 ^ k) = 1)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ delta, b delta ^ 3 = 1)
    (hphase : ∀ delta, scalarReturn N theta X K hK htheta hA g delta =
      ratio alpha delta.val * b delta)
    (ell : ℕ) (hell : ell.Prime) (hellthree : ¬ell ∣ 3)
    (R : FiniteCyclotomicRealisation X.val.realization)
    (P : Ideal (𝓞 R.field)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hell))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    {V : Type} [AddCommGroup V] [Module E V]
    (rho : Representation E N V) [Representation.IsIrreducible rho]
    (hinv : ∀ a : A, Nonempty (Representation.Equiv rho
      (NormalRepresentationInertia.conjugate N rho a)))
    (hmult : ¬3 ∣ ModularCoefficientHom.coefficient N rho
      (L.splittingReduction (residueField R.field P) E))
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : ∀ m : ℕ, ell.Coprime m → ∀ z : cyclotomicClosure,
      z ^ m = 1 → sigma.val z = z) :
    returnLine N theta X K hK htheta hA sigma = 1 ∧
      Irr.galoisConjugate hA sigma.val X.val = X.val ∧ b sigma = 1 := by
  have hcop : ell.Coprime 3 := hell.coprime_iff_not_dvd.mpr hellthree
  have hcube := original_return_cube_of_inertia N theta X K hK htheta hA g
    hgen alpha k halpha b hb hphase ell hcop sigma hfix
  have hinertia := R.coefficientRestriction_mem_inertia_of_prime_to_roots
    ell hell P sigma.val hfix
  obtain ⟨hline, hX⟩ := original_return_fixed_of_actual_multiplicity
    N theta X K hK htheta hA sigma hcube R P ell hell hellthree E hL L
      rho hinv hmult hinertia
  have hfixed : sigma.val (alpha : cyclotomicClosure) = alpha :=
    hfix (3 ^ k) (hcop.pow_right k) _ (congrArg Units.val halpha)
  exact ⟨hline, hX, original_residual_trivial_of_fixed_return
    N theta X K hK htheta hA g alpha b hphase sigma hfixed hline⟩

end Feit.E8CubicOriginalGlobalBrauerReturnR51
