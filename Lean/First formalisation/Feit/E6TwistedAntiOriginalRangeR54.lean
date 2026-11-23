import Feit.E6TwistedAntiA3InnerR54
import Feit.E6A5ComponentGenerationR44
import Feit.HeckeTwoCellScalarR16
import Feit.E6TwistedAntiTwoSpaceCircuitR52
import Feit.CommutantRangeExtensionR18

/-! The original ANTI9--10 construction on the same full component. The
actual A3 tensor A1 map and the scalar A1 generator give a surjective A3
map. Supported opposite generator lines and their quadratic relations give
the exact actor action BEFORE component projection, including when the
selected component is one-dimensional. The same normalized longest unit corrects the
two-space circuit, and the corrected operator restricts to each literal
primitive range. No full-commutant fixation or constituent extension is an
input. The actual group/series/support dictionary remains separate. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E6TwistedAntiOriginalRangeR54
open Representation CoxeterHeckePresentationR2 TypeA3FullTwistProductR52
open E6FullTwistNormalizationR43 HeckeBlockCorrectionR14
open E6TwistedAntiTwoSpaceCircuitR52
open LinearMap.GeneralLinearGroup CyclicAutomorphismAmbient

section Component
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  (q p : K) (E : TypeA K 4 q ⊗[K] TypeA K 2 p →ₐ[K] A)

def a3Map : TypeA K 4 q →ₐ[K] A := E6A5ComponentGenerationR44.left E

theorem a3Map_surjective (hE : Function.Surjective E) (r : K)
    (hgen : E (1 ⊗ₜ[K] generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : A)) :
    Function.Surjective (a3Map q p E) :=
  E6A5ComponentGenerationR44.left_surjective_of_rankOne p E r hgen hE

variable (f : A →ₐ[K] A)
  (hind : ∀ i : Fin 3, LinearIndependent K ![a3Map q p E (simple q i), (1 : A)])
  (hq : q ≠ 0) (hq1 : q ≠ 1)
  (hline : ∀ i : Fin 3, ∃ c : K,
    f (a3Map q p E (simple q i)) = c • a3Map q p E (simple q i.rev))

include hind hq hq1 hline in
/-- The support-line scalars are derived, not chosen as extra actor data. -/
theorem supported_opposition (i : Fin 3) :
    f (a3Map q p E (simple q i)) = a3Map q p E (simple q i.rev) := by
  have hquad (j : Fin 3) :
      a3Map q p E (simple q j) * a3Map q p E (simple q j) =
        (q - 1) • a3Map q p E (simple q j) + q • (1 : A) := by
    have hs : simple q j * simple q j =
        (q - 1) • simple q j + q • (1 : TypeA K 4 q) := by
      simpa only [simple, _root_.Algebra.smul_def, map_sub, map_one, mul_one] using
        generator_sq K (CoxeterMatrix.A 3) (fun _ => q) j
    simpa only [map_mul, map_add, map_smul, map_one] using congrArg (a3Map q p E) hs
  exact HeckeTwoCellScalarR16.transported_eq f _ _ (hind i.rev) q hq hq1
    (hquad i) (hquad i.rev) (hline i)

variable (mu : PartitionJordanStringsR3.PartitionOf 4)

/-- This is the same concrete longest unit, divided by the retained scalar. -/
def normalizedLongest : Aˣ :=
  normalizedUnit (E6TwistedAntiA3InnerR54.componentLongestUnit q hq (a3Map q p E))
    (TypeA3FullTwistNormalizationR52.normalizingScalar mu q)
    (TypeA3FullTwistNormalizationR52.normalizingScalar_ne_zero mu q hq)

variable {M Tab : Type*} [AddCommGroup M] [Module K M]
  (b : Module.Basis Tab K M)
  (labels : Tab → (Fin 4 ≃ TypeA3FullTwistScalarR52.Cells mu))
  (sigma : A →ₐ[K] Module.End K M) (hsigma : Function.Injective sigma)
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a3Map q p E (TypeA3FullTwistScalarR52.additive q k))) (b t) =
      q ^ TypeA3FullTwistScalarR52.cellContent mu (labels t k) • b t)

include hsigma hseminormal in
/-- This version consumes the already derived exact generator comparison and
therefore includes one-dimensional selected components. -/
theorem normalized_inner_of_generators (hE : Function.Surjective E) (r : K)
    (hgen : E (1 ⊗ₜ[K] generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : A))
    (hsimple : ∀ i : Fin 3,
      f (a3Map q p E (simple q i)) = a3Map q p E (simple q i.rev)) :
    normalizedLongest q p E hq mu ^ 2 = 1 ∧
      ∀ a : A, (normalizedLongest q p E hq mu).val * a *
        (normalizedLongest q p E hq mu).inv = f a := by
  exact E6TwistedAntiA3InnerR54.same_normalized_component mu q hq b labels
    (a3Map q p E) (a3Map_surjective q p E hE r hgen) sigma hsigma hseminormal f hsimple
end Component

section Projection
variable {K A0 A : Type*} [Field K] [Ring A0] [Algebra K A0]
  [Ring A] [Algebra K A] (q p : K)
  (E0 : TypeA K 4 q ⊗[K] TypeA K 2 p →ₐ[K] A0)
  (projection : A0 →ₐ[K] A) (f0 : A0 →ₐ[K] A0) (f : A →ₐ[K] A)
  (hind : ∀ i : Fin 3, LinearIndependent K ![a3Map q p E0 (simple q i), (1 : A0)])
  (hq : q ≠ 0) (hq1 : q ≠ 1)
  (hline : ∀ i : Fin 3, ∃ c : K,
    f0 (a3Map q p E0 (simple q i)) = c • a3Map q p E0 (simple q i.rev))
  (hproject : ∀ a : A0, projection (f0 a) = f (projection a))

include hind hq hq1 hline hproject in
/-- Support independence is required only BEFORE projection. No independence
of a scalar generator on a one-dimensional component is asserted. -/
theorem projected_supported_opposition (i : Fin 3) :
    f (a3Map q p (projection.comp E0) (simple q i)) =
      a3Map q p (projection.comp E0) (simple q i.rev) := by
  have h := congrArg projection (supported_opposition q p E0 f0 hind hq hq1 hline i)
  rw [hproject] at h
  exact h
end Projection

section Circuit
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  (I P : V ≃ₗ[K] W) (Q : W ≃ₗ[K] V)

/-- The literal operator from the original two-space circuit. -/
def circuitUnit : (Module.End K V)ˣ :=
  ofLinearEquiv (E6TwistedAntiTwoSpaceCircuitR52.corrected I P)

theorem circuit_period (hcomm : I.trans Q = P.trans I.symm)
    (n : ℕ) (hperiod : fieldSquare P Q ^ n = 1) :
    circuitUnit I P ^ (2 * n) = 1 := by
  have hp := E6TwistedAntiTwoSpaceCircuitR52.corrected_period I P Q hcomm n hperiod
  change ((generalLinearEquiv K V).symm (E6TwistedAntiTwoSpaceCircuitR52.corrected I P)) ^
    (2 * n) = 1
  rw [← map_pow, hp, map_one]
end Circuit

section Range
variable {K G V W A M Tab : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (q p : K) (E : TypeA K 4 q ⊗[K] TypeA K 2 p →ₐ[K] A)
  (hE : Function.Surjective E) (r : K)
  (hgen : E (1 ⊗ₜ[K] generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : A))
  (f : A →ₐ[K] A)
  (hq : q ≠ 0)
  (hsimple : ∀ i : Fin 3,
    f (a3Map q p E (simple q i)) = a3Map q p E (simple q i.rev))
  (mu : PartitionJordanStringsR3.PartitionOf 4) (b : Module.Basis Tab K M)
  (labels : Tab → (Fin 4 ≃ TypeA3FullTwistScalarR52.Cells mu))
  (sigma : A →ₐ[K] Module.End K M) (hsigma : Function.Injective sigma)
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a3Map q p E (TypeA3FullTwistScalarR52.additive q k))) (b t) =
      q ^ TypeA3FullTwistScalarR52.cellContent mu (labels t k) • b t)
  (I P : V ≃ₗ[K] W) (Q : W ≃ₗ[K] V)
  (hcomm : I.trans Q = P.trans I.symm)
  (n : ℕ) (hperiod : fieldSquare P Q ^ n = 1)
  (psi : MulAut G) (horder : orderOf psi = 2 * n)
  (hcov : ∀ g, (circuitUnit I P).val * rho g * (circuitUnit I P).inv = rho (psi g))
  (hconj : ∀ a : A, (alpha (f a)).toLinearMap =
    (circuitUnit I P).val * (alpha a).toLinearMap * (circuitUnit I P).inv)

local notation "B0" => normalizedLongest q p E hq mu
local notation "D0" => circuitUnit I P
local notation "C0" => HeckeBlockCorrectionR14.corrected rho alpha.toAlgHom D0 B0
local notation "Norm" => normalized_inner_of_generators q p E f hq mu b labels
  sigma hsigma hseminormal hE r hgen hsimple

include hE hgen hsimple hsigma hseminormal hconj in
theorem actual_inner (a : A) :
    (D0).val * actionMap rho alpha.toAlgHom a * (D0).inv =
      (actingUnit rho alpha.toAlgHom B0).val * actionMap rho alpha.toAlgHom a *
        (actingUnit rho alpha.toAlgHom B0).inv := by
  change (D0).val * (alpha a).toLinearMap * (D0).inv = _
  rw [← hconj a]
  have h := congrArg (actionMap rho alpha.toAlgHom) ((Norm).2 a)
  rw [map_mul, map_mul] at h
  change actionMap rho alpha.toAlgHom (f a) =
    actionMap rho alpha.toAlgHom (B0).val * actionMap rho alpha.toAlgHom a *
      actionMap rho alpha.toAlgHom (B0).inv
  exact h.symm

local notation "Inner" => actual_inner rho alpha q p E hE r hgen f hq hsimple
  mu b labels sigma hsigma hseminormal I P hconj

include hE hgen hsimple hsigma hseminormal hconj in
theorem corrected_full_commutes (a : IntertwiningMap rho rho) :
    Commute (C0).val a.toLinearMap := by
  obtain ⟨z, rfl⟩ := alpha.surjective a
  exact HeckeBlockCorrectionR14.corrected_commutes rho alpha.toAlgHom D0 B0 Inner z

include hE hgen hsimple hsigma hseminormal hconj hcomm hperiod horder in
theorem corrected_period : C0 ^ orderOf psi = 1 := by
  apply HeckeBlockCorrectionR14.corrected_pow rho alpha.toAlgHom D0 B0 Inner
  · rw [horder]
    exact circuit_period I P Q hcomm n hperiod
  · rw [horder, pow_mul, (Norm).1, one_pow]

include hcov in
theorem corrected_covariance (g : G) : (C0).val * rho g * (C0).inv = rho (psi g) :=
  HeckeBlockCorrectionR14.corrected_covariance rho alpha.toAlgHom D0 B0
    psi.toMonoidHom hcov g

local notation "Full" => corrected_full_commutes rho alpha q p E hE r hgen f hq
  hsimple mu b labels sigma hsigma hseminormal I P hconj
local notation "Power" => corrected_period rho alpha q p E hE r hgen f hq
  hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder hconj
local notation "Cov" => corrected_covariance rho alpha q p E hq mu I P psi hcov

/-- The constructed cyclic extension lives on the literal original range. -/
def extension (e : A) :
    Representation K (Ambient psi) (LinearMap.range (alpha e).toLinearMap) :=
  CommutantRangeExtensionR18.extension rho C0 Full psi Cov Power (alpha e)

local notation "Ext" => extension rho alpha q p E hE r hgen f hq hsimple
  mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder hcov hconj

theorem extension_inl (e : A) (g : G) :
    Ext e (SemidirectProduct.inl g) = (alpha e).range.toRepresentation g :=
  CommutantRangeExtensionR18.extension_inl rho C0 Full psi Cov Power (alpha e) g

theorem extension_generator_apply (e : A) (x : LinearMap.range (alpha e).toLinearMap) :
    (Ext e (CyclicAutomorphismRepresentationR14.generatorElement psi) x : V) =
      (D0).val ((actingUnit rho alpha.toAlgHom B0).inv (x : V)) := by
  exact CommutantRangeExtensionR18.extension_generator_apply rho C0 Full psi Cov Power (alpha e) x

theorem primitive_extension_irreducible [Finite G] [NeZero (Nat.card G : K)]
    (e : A) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    Representation.IsIrreducible (Ext e) :=
  CommutantRangeExtensionR18.primitive_extension_irreducible rho C0 Full psi Cov Power
    alpha.toRingEquiv e he
end Range
end Feit.E6TwistedAntiOriginalRangeR54
