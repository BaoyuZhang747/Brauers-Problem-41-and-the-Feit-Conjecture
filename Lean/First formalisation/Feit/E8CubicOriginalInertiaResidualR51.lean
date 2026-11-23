import Feit.E8CubicOriginalPhaseR51
import Feit.E8CubicOriginalBrauerMultiplicityR51

/-! The original inertia specialization of the SAME alpha, residual b, and X.
Fixation of prime-to-ell roots kills the 3-primary Kummer ratio. The actual
quotient generator then makes the whole return line cubic. The proved
Brauer-multiplicity consumer forces this line and b(sigma) to be one.
Actual finite-prime inertia and the original normal Brauer constituent are
kept explicit; their standard source dictionary is not replaced by support. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalInertiaResidualR51

open CyclicNormExtensionReturns CyclotomicKummerCocycle
open E8CubicOriginalPhaseR51 NumberField NumberFieldModularSystem

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A)

/-- On the original ell-inertia, the whole quotient return is cubic, because
one SAME primary alpha is fixed and the prescribed coset generates A/N. -/
theorem original_return_cube_of_inertia
    (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))
    (alpha : cyclotomicClosureˣ) (k : ℕ) (halpha : alpha ^ (3 ^ k) = 1)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hb : ∀ delta, b delta ^ 3 = 1)
    (hphase : ∀ delta, scalarReturn N theta X K hK htheta hA g delta =
      ratio alpha delta.val * b delta)
    (ell : ℕ) (hcop : ell.Coprime 3)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfix : ∀ m : ℕ, ell.Coprime m → ∀ z : cyclotomicClosure,
      z ^ m = 1 → sigma.val z = z) :
    returnLine N theta X K hK htheta hA sigma ^ 3 = 1 := by
  have hfixed : sigma.val (alpha : cyclotomicClosure) = alpha :=
    hfix (3 ^ k) (hcop.pow_right k) _ (congrArg Units.val halpha)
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

/-- The original cubic return of the SAME X is trivial, with its ordinary
return identity derived internally from the genuine extension torsor. -/
theorem original_return_fixed_of_actual_multiplicity [IsCyclic (A ⧸ N)]
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hcube : returnLine N theta X K hK htheta hA sigma ^ 3 = 1)
    (R : FiniteCyclotomicRealisation X.val.realization)
    (P : Ideal (𝓞 R.field)) [P.IsPrime]
    (ell : ℕ) [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (hell : ell.Prime) (hellthree : ¬ell ∣ 3)
    (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hell))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    {V : Type} [AddCommGroup V] [Module E V]
    (rho : Representation E N V) [Representation.IsIrreducible rho]
    (hinv : ∀ a : A, Nonempty (Representation.Equiv rho
      (NormalRepresentationInertia.conjugate N rho a)))
    (hmult : ¬3 ∣ ModularCoefficientHom.coefficient N rho
      (L.splittingReduction (residueField R.field P) E))
    (hinertia : R.coefficientRestriction sigma.val ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) :
    returnLine N theta X K hK htheta hA sigma = 1 ∧
      Irr.galoisConjugate hA sigma.val X.val = X.val := by
  let v := (returnLine N theta X K hK htheta hA sigma).comp (QuotientGroup.mk' N)
  have hreturn : Irr.galoisConjugate hA sigma.val X.val = X.val.twist v :=
    (congrArg Subtype.val (returnLine_smul N theta X K hK htheta hA sigma)).symm
  have hv : v = 1 := by
    apply R.original_cubic_return_trivial_of_brauer_multiplicity
      P E hell hellthree hA hL L N rho hinv hmult sigma.val v
    · intro n
      change returnLine N theta X K hK htheta hA sigma (QuotientGroup.mk' N n) = 1
      have hn : QuotientGroup.mk' N (n : A) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      rw [hn, map_one]
    · apply MonoidHom.ext
      intro a
      exact congrArg (fun f : (A ⧸ N) →* ℂˣ => f (QuotientGroup.mk' N a)) hcube
    · exact hreturn
    · exact hinertia
  refine ⟨?_, ?_⟩
  · apply MonoidHom.ext
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact congrArg (fun f : A →* ℂˣ => f a) hv
  · simpa only [hv, Irr.twist_one] using hreturn

/-- The same residual b is trivial at this inertia element once its actual
return and its primary phase are fixed. No replacement cochain is chosen. -/
theorem original_residual_trivial_of_fixed_return
    (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hphase : ∀ delta, scalarReturn N theta X K hK htheta hA g delta =
      ratio alpha delta.val * b delta)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hfixed : sigma.val (alpha : cyclotomicClosure) = alpha)
    (hline : returnLine N theta X K hK htheta hA sigma = 1) : b sigma = 1 := by
  have hratio : ratio alpha sigma.val = 1 := by
    unfold CyclotomicKummerCocycle.ratio
    apply div_eq_one.mpr
    apply Units.ext
    exact hfixed
  have hscalar : scalarReturn N theta X K hK htheta hA g sigma = 1 := by
    apply Units.ext
    apply Subtype.ext
    change ((LinearCharacterGalois.closure
      (returnLine N theta X K hK htheta hA sigma)
      (QuotientGroup.mk' N g) : cyclotomicClosure) : ℂ) = 1
    rw [LinearCharacterGalois.closure_coe, hline]
    rfl
  have h := hphase sigma
  rw [hscalar, hratio, one_mul] at h
  exact h.symm

end Feit.E8CubicOriginalInertiaResidualR51
