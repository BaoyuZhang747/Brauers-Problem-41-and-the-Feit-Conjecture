import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! An actual place above X = 1 in the SAME finite extension of Complex(X).
The prime, local PID, fraction-field embedding and specialization are constructed.
No claim of integral monomial exponents or irreducible specialization is made. -/
noncomputable section
namespace Feit.FiniteExtensionPlaceAtOneR27
open scoped Polynomial nonZeroDivisors

/-- The fixed polynomial embedding is the composite through the given rational field. -/
abbrev coefficientAlgebra (F : Type*) [Field F] [Algebra (RatFunc ℂ) F] :
    Algebra ℂ[X] F := Algebra.compHom F (algebraMap ℂ[X] (RatFunc ℂ))

attribute [local instance 100] coefficientAlgebra

variable (F : Type*) [Field F] [Algebra (RatFunc ℂ) F]
  [FiniteDimensional (RatFunc ℂ) F]

local instance coefficientTower : IsScalarTower ℂ[X] (RatFunc ℂ) F :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance closureFraction : IsFractionRing (integralClosure ℂ[X] F) F :=
  integralClosure.isFractionRing_of_finite_extension (A := ℂ[X]) (RatFunc ℂ) F

local instance closureDedekind : IsDedekindDomain (integralClosure ℂ[X] F) :=
  integralClosure.isDedekindDomain ℂ[X] (RatFunc ℂ) F

/-- The canonical local-ring embedding into the original field F. -/
abbrev localFieldAlgebra (Q : Ideal (integralClosure ℂ[X] F)) [Q.IsPrime] :
    Algebra (Localization.AtPrime Q) F :=
  IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime Q) F
    Q.primeCompl (integralClosure ℂ[X] F)⁰ (by
      intro x hx
      rw [mem_nonZeroDivisors_iff_ne_zero]
      exact fun h => hx (h.symm ▸ Q.zero_mem))

/-- Polynomial coefficients enter the local ring through the same integral closure. -/
abbrev localPolynomialAlgebra (Q : Ideal (integralClosure ℂ[X] F)) [Q.IsPrime] :
    Algebra ℂ[X] (Localization.AtPrime Q) :=
  inferInstance

theorem localField_tower (Q : Ideal (integralClosure ℂ[X] F)) [Q.IsPrime] :
    letI := localFieldAlgebra F Q
    IsScalarTower (integralClosure ℂ[X] F) (Localization.AtPrime Q) F := by
  exact IsLocalization.localization_isScalarTower_of_submonoid_le
    (Localization.AtPrime Q) F Q.primeCompl (integralClosure ℂ[X] F)⁰ (by
      intro x hx
      rw [mem_nonZeroDivisors_iff_ne_zero]
      exact fun h => hx (h.symm ▸ Q.zero_mem))

theorem localField_fraction (Q : Ideal (integralClosure ℂ[X] F)) [Q.IsPrime] :
    letI := localFieldAlgebra F Q
    IsFractionRing (Localization.AtPrime Q) F := by
  letI := localFieldAlgebra F Q
  letI := localField_tower F Q
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    Q.primeCompl (Localization.AtPrime Q) F

theorem localField_polynomial_tower (Q : Ideal (integralClosure ℂ[X] F)) [Q.IsPrime] :
    letI := localFieldAlgebra F Q
    letI := localPolynomialAlgebra F Q
    IsScalarTower ℂ[X] (Localization.AtPrime Q) F := by
  letI := localFieldAlgebra F Q
  letI := localPolynomialAlgebra F Q
  letI := localField_tower F Q
  apply IsScalarTower.of_algebraMap_eq
  intro p
  change algebraMap ℂ[X] F p =
    algebraMap (Localization.AtPrime Q) F
      (algebraMap (integralClosure ℂ[X] F) (Localization.AtPrime Q)
        (algebraMap ℂ[X] (integralClosure ℂ[X] F) p))
  rw [← IsScalarTower.algebraMap_apply (integralClosure ℂ[X] F)
    (Localization.AtPrime Q) F, ← IsScalarTower.algebraMap_apply ℂ[X]
      (integralClosure ℂ[X] F) F]

/-- The residue constants are all of the maximal quotient, so its map to C is derived. -/
theorem exists_residue_map (B : Type*) [CommRing B] [Algebra ℂ[X] B]
    [Algebra.IsIntegral ℂ[X] B] (Q : Ideal B) [Q.IsMaximal]
    (hQ : Q.comap (algebraMap ℂ[X] B) = RingHom.ker (Polynomial.evalRingHom (1 : ℂ))) :
    ∃ δ : B →+* ℂ, (∀ b, δ b = 0 ↔ b ∈ Q) ∧
      ∀ p : ℂ[X], δ (algebraMap ℂ[X] B p) = p.eval 1 := by
  let c : ℂ →+* B ⧸ Q := (algebraMap ℂ[X] (B ⧸ Q)).comp Polynomial.C
  have hX : algebraMap ℂ[X] (B ⧸ Q) (Polynomial.X - 1) = 0 := by
    change Ideal.Quotient.mk Q (algebraMap ℂ[X] B (Polynomial.X - 1)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change Polynomial.X - 1 ∈ Q.comap (algebraMap ℂ[X] B)
    rw [hQ]
    change (Polynomial.X - 1 : ℂ[X]).eval 1 = 0
    simp
  have hpoly : algebraMap ℂ[X] (B ⧸ Q) =
      c.comp (Polynomial.evalRingHom (1 : ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rfl
    · simpa only [map_sub, map_one, sub_eq_zero, RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one] using hX
  letI : Algebra ℂ (B ⧸ Q) := c.toAlgebra
  letI : Algebra ℂ[X] ℂ := (Polynomial.evalRingHom (1 : ℂ)).toAlgebra
  letI : IsScalarTower ℂ[X] ℂ (B ⧸ Q) :=
    IsScalarTower.of_algebraMap_eq' hpoly
  letI : Algebra.IsIntegral ℂ (B ⧸ Q) := Algebra.IsIntegral.tower_top ℂ[X]
  let e : ℂ ≃+* B ⧸ Q := RingEquiv.ofBijective (algebraMap ℂ (B ⧸ Q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let δ : B →+* ℂ := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  refine ⟨δ, ?_, ?_⟩
  · intro b
    constructor
    · intro hb
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply e.symm.injective
      change e.symm (Ideal.Quotient.mk Q b) = 0 at hb
      simpa only [map_zero] using hb
    · intro hb
      change e.symm (Ideal.Quotient.mk Q b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  · intro p
    change e.symm (algebraMap ℂ[X] (B ⧸ Q) p) = p.eval 1
    rw [RingHom.congr_fun hpoly p]
    change e.symm (e (p.eval 1)) = p.eval 1
    exact e.symm_apply_apply _

/-- A nonzero maximal prime above eval1, its actual local PID and specialization.
Both canonical scalar structures in the conclusion are named above; the fraction field is F. -/
theorem exists_place :
    ∃ (Q : Ideal (integralClosure ℂ[X] F)) (hQ : Q.IsMaximal),
      Q ≠ ⊥ ∧
      Q.comap (algebraMap ℂ[X] (integralClosure ℂ[X] F)) =
        RingHom.ker (Polynomial.evalRingHom (1 : ℂ)) ∧
      (letI : Q.IsMaximal := hQ
       letI := localFieldAlgebra F Q
       letI := localPolynomialAlgebra F Q
       IsDiscreteValuationRing (Localization.AtPrime Q) ∧
       IsScalarTower (integralClosure ℂ[X] F) (Localization.AtPrime Q) F ∧
       IsScalarTower ℂ[X] (Localization.AtPrime Q) F ∧
       IsFractionRing (Localization.AtPrime Q) F ∧
       ∃ ε : Localization.AtPrime Q →+* ℂ,
         ∀ p : ℂ[X], ε (algebraMap ℂ[X] (Localization.AtPrime Q) p) = p.eval 1) := by
  classical
  let B := integralClosure ℂ[X] F
  let m : Ideal ℂ[X] := RingHom.ker (Polynomial.evalRingHom (1 : ℂ))
  letI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective
    (Polynomial.evalRingHom (1 : ℂ)) (Polynomial.eval_surjective 1)
  have hiF : Function.Injective (algebraMap ℂ[X] F) :=
    (algebraMap (RatFunc ℂ) F).injective.comp (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
  have hiB : Function.Injective (algebraMap ℂ[X] B) := by
    intro p q hpq
    apply hiF
    simpa only [← IsScalarTower.algebraMap_apply ℂ[X] B F] using
      congrArg (algebraMap B F) hpq
  obtain ⟨Q, hQ, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := B) m (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hiB]; exact bot_le)
  letI : Q.IsMaximal := hQ
  have hx : algebraMap ℂ[X] B (Polynomial.X - 1) ∈ Q := by
    change Polynomial.X - 1 ∈ Q.comap (algebraMap ℂ[X] B)
    rw [hcomap]
    change (Polynomial.X - 1 : ℂ[X]).eval 1 = 0
    simp
  have hne : Q ≠ ⊥ := by
    intro hzero
    have h : algebraMap ℂ[X] B (Polynomial.X - 1) = 0 := by
      simpa only [hzero, Ideal.mem_bot] using hx
    have hp : (Polynomial.X - 1 : ℂ[X]) = 0 := hiB (by simpa only [map_zero] using h)
    have hc := congrArg (fun p : ℂ[X] => p.coeff 1) hp
    simpa [Polynomial.coeff_one] using hc
  letI := localFieldAlgebra F Q
  letI := localPolynomialAlgebra F Q
  letI : IsScalarTower B (Localization.AtPrime Q) F := localField_tower F Q
  letI : IsScalarTower ℂ[X] (Localization.AtPrime Q) F := localField_polynomial_tower F Q
  letI : IsFractionRing (Localization.AtPrime Q) F := localField_fraction F Q
  have hDVR : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      B hne (Localization.AtPrime Q)
  obtain ⟨δ, hδ, hδp⟩ := exists_residue_map B Q hcomap
  have hunit : ∀ y : Q.primeCompl, IsUnit (δ y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    exact fun hy => y.property ((hδ y).mp hy)
  let ε : Localization.AtPrime Q →+* ℂ := IsLocalization.lift hunit
  refine ⟨Q, hQ, hne, hcomap, hDVR, inferInstance, inferInstance, inferInstance, ε, ?_⟩
  intro p
  change ε (algebraMap B (Localization.AtPrime Q) (algebraMap ℂ[X] B p)) = p.eval 1
  exact (IsLocalization.lift_eq hunit _).trans (hδp p)

end Feit.FiniteExtensionPlaceAtOneR27
