import Feit.CoxeterGalleryRegularGlobalR30
import Feit.F4CoxeterCoefficientRowsR30
import Feit.SameRootCyclotomicLineR29

/-! The seven original F4 Coxeter rows, before their Lang lower attachment.
The genuine degree-specific cohomology and trace interpretation are uniform
under coefficient extension and are fixed independently of alpha. The same
root and one global extension are then chosen before all coefficient actions.
The four nonreal cuspidals use K12; the three B2 rows use K8. -/
noncomputable section
namespace Feit.F4OriginalCoxeterUpperR30
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient G2CoxeterOriginalGalleryR29
open F4CoxeterCoefficientRowsR30

universe u
variable {X Borels : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (D : Geometry (B := Borels) sigma f hr)

/-- The original cohomological source, with its degree supplied by the
published row. Only coefficient extensions depend on the normalization root.
No normalized period, extension, character invariance or return is supplied. -/
structure UniformCohomologyInput
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (xi r : Kˣ) (chi : Irr (fixed sigma (2 * f))) where
  models : ∀ (alpha : cyclotomicClosureˣ)
    (v : CoxeterGalleryRegularGlobalR30.Places K hK hI (sigma := sigma) (hr := hr) alpha),
    CyclotomicLocalKummer.LocalModel
      (CoxeterGalleryRegularGlobalR30.baseField K hK hI (sigma := sigma) (hr := hr) alpha)
      (CoxeterGalleryRegularGlobalR30.coefficientField K hK hI (sigma := sigma) (hr := hr) alpha) v
  cohomology : ∀ (alpha : cyclotomicClosureˣ)
    (v : CoxeterGalleryRegularGlobalR30.Places K hK hI (sigma := sigma) (hr := hr) alpha),
    ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      G2CoxeterOriginalGlobalUpperR29.Cohomology.{u} D
        (v.adicCompletion
          (CoxeterGalleryRegularGlobalR30.baseField K hK hI (sigma := sigma) (hr := hr) alpha))
  trace : ∀ alpha : cyclotomicClosureˣ,
    CoxeterGalleryRegularGlobalR30.TraceInput D K hK hI alpha xi r chi
      (models alpha) (cohomology alpha)
  virtual : ∀ (alpha : cyclotomicClosureˣ)
    (v : CoxeterGalleryRegularGlobalR30.Places K hK hI (sigma := sigma) (hr := hr) alpha),
    letI : CharZero (models alpha v).closure :=
      charZero_of_injective_ringHom (models alpha v).coefficientEmbedding.injective
    ∀ j : cyclotomicClosure →ₐ[ℚ] (models alpha v).closure,
      CyclotomicVirtualTraceComparisonInputR29.Input
        (Ambient (automorphism sigma (2 * f) hr)) (models alpha v).closure j

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (xi : Kˣ)
  (chi : Irr (fixed sigma (2 * f)))

/-- The same chosen root and upper character, with full exceptional
invariance and the common all-element quotient return. -/
def UpperConclusion : Prop :=
  ∃ alpha : cyclotomicClosureˣ,
    ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = ((xi : K) : ℂ) ^ (f + 1) ∧
    (∀ (e : Subgroup.zpowers (automorphism sigma (2 * f) hr))
      (g : fixed sigma (2 * f)), chi (e.val g) = chi g) ∧
    ∃ Z : Irr (Ambient (automorphism sigma (2 * f) hr)),
      (∀ g : fixed sigma (2 * f), Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
        (tau : (IntermediateField.restrict hK).fixingSubgroup),
        ∃ ell : Ambient (automorphism sigma (2 * f) hr) ⧸
            normal (automorphism sigma (2 * f) hr) →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal (automorphism sigma (2 * f) hr)))) ∧
          (ell (generator (automorphism sigma (2 * f) hr)) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)

include hr in
theorem exists_same_root (m : ℕ) (hm : 0 < m)
    (hxi : (((xi : K) : ℂ) ^ m) = 1) :
    ∃ alpha : cyclotomicClosureˣ,
      ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = ((xi : K) : ℂ) ^ (f + 1) := by
  have hp : (((xi : K) : ℂ) ^ (f + 1)) ^ m = 1 := by
    calc
      (((xi : K) : ℂ) ^ (f + 1)) ^ m = (((xi : K) : ℂ) ^ m) ^ (f + 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 1 := by rw [hxi, one_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((xi : K) : ℂ) ^ (f + 1)) hr
  obtain ⟨alpha, ha⟩ := SameRootCyclotomicLineR29.exists_same_root_unit z
    (((xi : K) : ℂ) ^ (f + 1)) (2 * f) m hr hm hz hp
  exact ⟨alpha, by rw [ha]; exact hz⟩

theorem exists_upper_of_phase_power (hI : Complex.I ∈ K) (r : Kˣ)
    (m : ℕ) (hm : 0 < m) (hxi : (((xi : K) : ℂ) ^ m) = 1)
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (hchi : chi.field ≤ K)
    (U : UniformCohomologyInput.{u} D K hK hI xi r chi)
    (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
    (hN : BrauerRealisationInput (normal (automorphism sigma (2 * f) hr)))
    (hQ : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr) ⧸
      normal (automorphism sigma (2 * f) hr))) :
    UpperConclusion (hr := hr) K hK xi chi := by
  obtain ⟨alpha, ha⟩ := exists_same_root K xi m hm hxi (hr := hr)
  obtain ⟨Z, hZn, hZ⟩ := CoxeterGalleryRegularGlobalR30.exists_returns
    D K hK hI alpha xi r ha chi horder (U.models alpha) (U.cohomology alpha)
    hchi (U.trace alpha) (U.virtual alpha) hA hN hQ
  have hinv := CoxeterGalleryRegularGlobalR30.original_invariant_of_trace
    D K hK hI alpha xi r ha chi horder (U.models alpha) (U.cohomology alpha) (U.trace alpha)
  refine ⟨alpha, ha, ?_, Z, hZn, ?_⟩
  · exact character_zpowers_invariant (automorphism sigma (2 * f) hr) chi hinv
  · intro hA' tau
    exact hZ tau

/-- The four nonreal cuspidal phases, with the original chosen cubic root. -/
def NonrealPhase (xi : (cyclotomicField 12)ˣ) : Prop :=
  ((xi : cyclotomicField 12) : ℂ) = Complex.I ∨
  ((xi : cyclotomicField 12) : ℂ) = -Complex.I ∨
  ((xi : cyclotomicField 12) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ∨
  ((xi : cyclotomicField 12) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2

theorem nonreal_phase_pow (xi : (cyclotomicField 12)ˣ) (hxi : NonrealPhase xi) :
    ((xi : cyclotomicField 12) : ℂ) ^ 12 = 1 := by
  have hz : (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 3 = 1 :=
    G2FixedSixCharacterR26.zeta3_primitive.pow_eq_one
  rcases hxi with hx | hx | hx | hx
  · rw [hx]
    norm_num [pow_succ, Complex.I_mul_I]
  · rw [hx]
    norm_num [pow_succ, Complex.I_mul_I]
  · rw [hx, show 12 = 3 * 4 by decide, pow_mul, hz, one_pow]
  · rw [hx, ← pow_mul, show 2 * 12 = 3 * 8 by decide, pow_mul, hz, one_pow]

theorem nonreal_upper (xi : (cyclotomicField 12)ˣ) (hxi : NonrealPhase xi)
    (chi : Irr (fixed sigma (2 * f))) (hchi : chi.field ≤ cyclotomicField 12)
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (U : UniformCohomologyInput.{u} D (cyclotomicField 12)
      (cyclotomicField_le_closure (by decide)) twelfth_I_mem xi twelfthFactor chi)
    (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
    (hN : BrauerRealisationInput (normal (automorphism sigma (2 * f) hr)))
    (hQ : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr) ⧸
      normal (automorphism sigma (2 * f) hr))) :
    UpperConclusion (hr := hr) (cyclotomicField 12) (cyclotomicField_le_closure (by decide)) xi chi := by
  exact exists_upper_of_phase_power D (cyclotomicField 12)
    (cyclotomicField_le_closure (by decide)) xi chi twelfth_I_mem twelfthFactor
    12 (by decide) (nonreal_phase_pow xi hxi) horder hchi U hA hN hQ

/-- j=0,1,2 indexes epsilon,r,1, with q-exponents1,2,3 and degrees4,5,6. -/
theorem b2_upper (j : Fin 3) (chi : Irr (fixed sigma (2 * f)))
    (hchi : chi.field = ⊥)
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (U : UniformCohomologyInput.{u} D (cyclotomicField 8)
      (cyclotomicField_le_closure (by decide)) eighth_I_mem (-1)
      (eighthRoot ^ (j.val + 1)) chi)
    (hA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
    (hN : BrauerRealisationInput (normal (automorphism sigma (2 * f) hr)))
    (hQ : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr) ⧸
      normal (automorphism sigma (2 * f) hr))) :
    UpperConclusion (hr := hr) (cyclotomicField 8) (cyclotomicField_le_closure (by decide)) (-1) chi := by
  apply exists_upper_of_phase_power D (cyclotomicField 8)
    (cyclotomicField_le_closure (by decide)) (-1) chi eighth_I_mem
    (eighthRoot ^ (j.val + 1)) 2 (by decide) (by norm_num) horder
  · rw [hchi]
    exact bot_le
  · exact U
  · exact hA
  · exact hN
  · exact hQ

end Feit.F4OriginalCoxeterUpperR30
