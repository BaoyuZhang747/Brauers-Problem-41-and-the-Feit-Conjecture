import Feit.E6AmbientPermutationActionsR44
import Feit.CommutantRangeExtensionR18

/-! Original E6 Step 2 on the full induced space K[G]e. The actual Carter
commutant basis is identified with normalized fixed-representative sandwich
operators. Basis spanning then proves that the original field permutation
commutes with EVERY intertwiner, before any primitive-range restriction.
The same operator has its original covariance and period, so the retained
range construction gives the prescribed cyclic extension. The Carter basis
and literal operator identification remain precise cited-model inputs;
no component independence, full-commutant fixation or extension is assumed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E6AmbientCommutantR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open LinearMap.GeneralLinearGroup CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14

variable {K G : Type*} [Field K] [Group G] (B : Subgroup G) [Fintype B]
  (a : MulAut G) (aB : MulAut B)
  (hB : ∀ b : B, a (b : G) = (aB b : G))
  (theta : B → K) (htheta : ∀ b, theta (aB b) = theta b)

local notation "e0" => weightedAverage B theta
local notation "V0" => PrincipalSpace (K := K) (weightedAverage B theta)
local notation "R0" => originalRepresentation (weightedAverage B theta)
local notation "f0" => fieldOperator B a aB hB theta htheta

/-- The original field permutation, as an invertible endomorphism. -/
def fieldUnit : (Module.End K V0)ˣ := ofLinearEquiv f0
local notation "C0" => fieldUnit B a aB hB theta htheta

/-- Original left-action covariance, derived on the ambient principal space. -/
theorem covariance (g : G) : (C0).val * R0 g * (C0).inv = R0 (a g) := by
  apply LinearMap.ext
  intro x
  have h := original_covariance e0 a
    (weightedAverage_fixed B a aB hB theta htheta) g ((f0).symm x)
  change f0 (R0 g ((f0).symm x)) = R0 (a g) (f0 ((f0).symm x)) at h
  change f0 (R0 g ((f0).symm x)) = R0 (a g) x
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- The original field period is retained; no exact-order claim is needed. -/
theorem period : C0 ^ orderOf a = 1 := by
  have hp : f0 ^ orderOf a = 1 := original_permutation_order e0 a
    (weightedAverage_fixed B a aB hB theta htheta)
    (orderOf a) (pow_orderOf_eq_one a)
  change ((generalLinearEquiv K V0).symm f0) ^ orderOf a = 1
  rw [← map_pow, hp, map_one]

variable {W : Type*}
  (carter : Module.Basis W K (IntertwiningMap
    (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta))))
  (representative : W → G) (scale : W → K)
  (hfixed : ∀ w, a (representative w) = representative w)
  (hoperator : ∀ w, (carter w).toLinearMap = scale w •
    sandwichOperator (weightedAverage B theta) (MonoidAlgebra.single (representative w) (1 : K)))

include hfixed hoperator in
/-- Spanning by the ACTUAL commutant basis gives ambient commutation. -/
theorem full_commutant (u : IntertwiningMap R0 R0) :
    Commute (C0).val u.toLinearMap := by
  let forget : IntertwiningMap R0 R0 →ₗ[K] Module.End K V0 :=
    IntertwiningMap.toLinearMapl R0 R0
  let left : IntertwiningMap R0 R0 →ₗ[K] Module.End K V0 :=
    (LinearMap.mulLeft K (C0).val).comp forget
  let right : IntertwiningMap R0 R0 →ₗ[K] Module.End K V0 :=
    (LinearMap.mulRight K (C0).val).comp forget
  have heq : left = right := by
    apply carter.ext
    intro w
    change (C0).val * (carter w).toLinearMap = (carter w).toLinearMap * (C0).val
    rw [hoperator]
    exact (normalized_representative_commutes B a aB hB theta htheta
      (representative w) (hfixed w) (scale w)).eq
  exact LinearMap.congr_fun heq u

/-- Restriction of the original operator to any actual intertwiner range. -/
def rangeOperator (u : IntertwiningMap R0 R0) :
    (Module.End K (LinearMap.range u.toLinearMap))ˣ :=
  CommutantRangeExtensionR18.rangeOperator R0 C0
    (full_commutant B a aB hB theta htheta carter representative scale hfixed hoperator) u

theorem rangeOperator_apply (u : IntertwiningMap R0 R0)
    (x : LinearMap.range u.toLinearMap) :
    ((rangeOperator B a aB hB theta htheta carter representative scale hfixed hoperator u).val x : V0) =
      (C0).val (x : V0) := rfl

/-- The same field operator gives the actual cyclic extension on the range. -/
def extension (u : IntertwiningMap R0 R0) :
    Representation K (Ambient a) (LinearMap.range u.toLinearMap) :=
  CommutantRangeExtensionR18.extension R0 C0
    (full_commutant B a aB hB theta htheta carter representative scale hfixed hoperator)
    a (covariance B a aB hB theta htheta) (period B a aB hB theta htheta) u

theorem extension_inl (u : IntertwiningMap R0 R0) (g : G) :
    extension B a aB hB theta htheta carter representative scale hfixed hoperator u
      (SemidirectProduct.inl g) = u.range.toRepresentation g :=
  CommutantRangeExtensionR18.extension_inl R0 C0
    (full_commutant B a aB hB theta htheta carter representative scale hfixed hoperator)
    a (covariance B a aB hB theta htheta) (period B a aB hB theta htheta) u g

theorem extension_generator_apply (u : IntertwiningMap R0 R0)
    (x : LinearMap.range u.toLinearMap) :
    (extension B a aB hB theta htheta carter representative scale hfixed hoperator u
      (generatorElement a) x : V0) = (C0).val (x : V0) :=
  CommutantRangeExtensionR18.extension_generator_apply R0 C0
    (full_commutant B a aB hB theta htheta carter representative scale hfixed hoperator)
    a (covariance B a aB hB theta htheta) (period B a aB hB theta htheta) u x

end Feit.E6AmbientCommutantR44
