import Feit.E8CubicOriginalFiniteInertiaR51
import Feit.E8CubicOriginalInertiaResidualR51

/-! The finite cyclotomic interface required by the original conductor
witness. Preserve the same X, alpha, b and actual R/P/L; no global profinite
lift or all-prime-to-ell-root fixation is needed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalFiniteBrauerReturnR51
open CyclicNormExtensionReturns CyclotomicKummerCocycle
open E8CubicOriginalPhaseR51 E8CubicOriginalInertiaResidualR51
open NumberField NumberFieldModularSystem
variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A)

/-- The actual quotient generator turns the scalar cubic residual into a
whole cubic return whenever the SAME chosen alpha is fixed. -/
theorem original_return_cube_of_fixed_alpha
    (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))
    (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ delta, b delta ^ 3 = 1)
    (hphase : ∀ delta, scalarReturn N theta X K hK htheta hA g delta =
      ratio alpha delta.val * b delta)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfixed : sigma.val (alpha : cyclotomicClosure) = alpha) :
    returnLine N theta X K hK htheta hA sigma ^ 3 = 1 := by
  have hratio : ratio alpha sigma.val = 1 := by
    unfold CyclotomicKummerCocycle.ratio
    apply div_eq_one.mpr
    apply Units.ext
    exact hfixed
  have hscalar : scalarReturn N theta X K hK htheta hA g sigma ^ 3 = 1 := by
    rw [hphase, hratio, one_mul]
    exact hb sigma
  have hgenroot : returnLine N theta X K hK htheta hA sigma
      (QuotientGroup.mk' N g) ^ 3 = 1 := by
    apply Units.ext
    have h := congrArg (fun z : cyclotomicClosureˣ => ((z : cyclotomicClosure) : ℂ)) hscalar
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, IntermediateField.coe_pow,
      IntermediateField.coe_one, scalarReturn, LinearCharacterGalois.closure_coe] using h
  apply MonoidHom.ext
  intro q
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen q)
  rw [map_zpow]
  simp only [MonoidHom.pow_apply, hgenroot, one_zpow, MonoidHom.one_apply]

/-- A single finite root modulus suffices for the actual modular argument:
it contains both the matrix-index ell-complement and the chosen alpha order. -/
theorem original_finite_inertia_return_trivial [IsCyclic (A ⧸ N)]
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
    (d : ℕ) (hindex : ordCompl[ell] R.index ∣ d) (halphad : 3 ^ k ∣ d)
    (hfix : ∀ z : cyclotomicClosure, z ^ d = 1 → sigma.val z = z) :
    returnLine N theta X K hK htheta hA sigma = 1 ∧
      Irr.galoisConjugate hA sigma.val X.val = X.val ∧ b sigma = 1 := by
  have hfixed : sigma.val (alpha : cyclotomicClosure) = alpha := by
    apply hfix
    obtain ⟨v, rfl⟩ := halphad
    have ha : (alpha : cyclotomicClosure) ^ (3 ^ k) = 1 := congrArg Units.val halpha
    rw [pow_mul, ha, one_pow]
  have hcube := original_return_cube_of_fixed_alpha N theta X K hK htheta hA g
    hgen alpha b hb hphase sigma hfixed
  have hinertia := R.coefficientRestriction_mem_inertia_of_finite_roots
    ell hell P sigma.val d hindex hfix
  obtain ⟨hline, hX⟩ := original_return_fixed_of_actual_multiplicity
    N theta X K hK htheta hA sigma hcube R P ell hell hellthree E hL L
      rho hinv hmult hinertia
  exact ⟨hline, hX, original_residual_trivial_of_fixed_return
    N theta X K hK htheta hA g alpha b hphase sigma hfixed hline⟩


end Feit.E8CubicOriginalFiniteBrauerReturnR51
