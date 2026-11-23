import Feit.FiniteFrobeniusPowerTransformR3
import Feit.FiniteTorusCharacterFourierR3
import Feit.StandardUnitaryDeterminantQuotientR3

/-!
# Literal determinant scalar groups and degree-one fixed tori

Finite field units, and the actual quadratic norm-one subgroup, identify
with the degree-one split and inverse-Frobenius fixed tori through the
literal coefficient embedding (the explicit F-algebra embedding in the unitary case). Surjectivity is scalar descent through
the roots of X^q-X (respectively X^(q^2)-X), not a chosen cyclic-group
isomorphism. Algebraic closedness and character-formula covariance are
not assumed.
-/

noncomputable section
namespace Feit.DeterminantScalarTorusR5
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteScalarFrobeniusOrbitsR3
open FiniteTorusCharacterFourierR3 FiniteFrobeniusPowerTransformR3
open QuadraticFiniteFieldTraceOneR2 CenteredUnitaryScalarCentralizerR3

section Embeddings
variable {E L : Type*} [Field E] [Field L]

theorem unitsMap_injective (e : E →+* L) :
    Function.Injective (Units.map e.toMonoidHom) := by
  intro x y h
  apply Units.ext
  exact e.injective (congrArg (fun u : Lˣ => (u : L)) h)

theorem exists_unit_of_range (e : E →+* L) (u : Lˣ)
    (hu : (u : L) ∈ Set.range e) :
    ∃ v : Eˣ, Units.map e.toMonoidHom v = u := by
  obtain ⟨a, ha⟩ := hu
  have ha0 : a ≠ 0 := by
    intro hz
    apply Units.ne_zero u
    simpa only [hz, map_zero] using ha.symm
  refine ⟨Units.mk0 a ha0, ?_⟩
  apply Units.ext
  exact ha
end Embeddings

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def linearUnitsHom : Fˣ →* fixedTorus (scalarFrobenius F L) 1 where
  toFun x := ⟨Units.map (algebraMap F L).toMonoidHom x, by
    change scalarFrobenius F L _ = _
    rw [linear_apply]
    apply Units.ext
    exact (pow_card_eq_iff_range (algebraMap F L) _).mpr ⟨(x : F), rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

@[simp] theorem linearUnitsHom_val (x : Fˣ) :
    (linearUnitsHom F L x).val = Units.map (algebraMap F L).toMonoidHom x := rfl

theorem linearUnitsHom_injective : Function.Injective (linearUnitsHom F L) := by
  intro x y h
  exact unitsMap_injective (algebraMap F L) (congrArg Subtype.val h)

theorem linearUnitsHom_surjective : Function.Surjective (linearUnitsHom F L) := by
  intro x
  have hx := x.property
  change scalarFrobenius F L x.val = x.val at hx
  rw [linear_apply] at hx
  have hv : (x.val : L) ^ Nat.card F = (x.val : L) :=
    congrArg (fun u : Lˣ => (u : L)) hx
  obtain ⟨a, ha⟩ := exists_unit_of_range (algebraMap F L) x.val
    ((pow_card_eq_iff_range (algebraMap F L) _).mp hv)
  exact ⟨a, Subtype.ext ha⟩

/-- The literal coefficient embedding of the actual split determinant group. -/
def linearUnitsEquiv : Fˣ ≃* fixedTorus (scalarFrobenius F L) 1 :=
  MulEquiv.ofBijective (linearUnitsHom F L)
    ⟨linearUnitsHom_injective F L, linearUnitsHom_surjective F L⟩

@[simp] theorem linearUnitsEquiv_val (x : Fˣ) :
    (linearUnitsEquiv F L x).val = Units.map (algebraMap F L).toMonoidHom x := rfl

section Unitary
variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

def unitaryUnitsHom : normOneUnits F K hquad →*
    fixedTorus (inverseFrobenius F L) 1 where
  toFun z := ⟨Units.map e.toRingHom.toMonoidHom z.val, by
    change inverseFrobenius F L _ = _
    have hz : z.val ^ Nat.card F * z.val = 1 := by
      apply Units.ext
      have hz := (mem_normOneUnits F K hquad z.val).mp z.property
      simpa only [sigma_apply, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_one] using hz
    have hm : (Units.map e.toRingHom.toMonoidHom z.val) ^ Nat.card F *
        Units.map e.toRingHom.toMonoidHom z.val = 1 := by
      rw [← map_pow, ← map_mul, hz, map_one]
    have hi := inv_eq_of_mul_eq_one_right hm
    apply Units.ext
    simpa only [inverseFrobenius_val, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val] using congrArg (fun u : Lˣ => (u : L)) hi⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

@[simp] theorem unitaryUnitsHom_val (x : normOneUnits F K hquad) :
    (unitaryUnitsHom F L K hquad e x).val =
      Units.map e.toRingHom.toMonoidHom x.val := rfl

theorem unitaryUnitsHom_injective :
    Function.Injective (unitaryUnitsHom F L K hquad e) := by
  intro x y h
  apply Subtype.ext
  exact unitsMap_injective e.toRingHom (congrArg Subtype.val h)

theorem unitaryUnitsHom_surjective :
    Function.Surjective (unitaryUnitsHom F L K hquad e) := by
  intro x
  have hx := x.property
  change inverseFrobenius F L x.val = x.val at hx
  have hs : x.val ^ (Nat.card F * Nat.card F) = x.val := by
    rw [← unitary_square F L, hx, hx]
  let : Finite K := finite_extension F K hquad
  have hv : (x.val : L) ^ Nat.card K = (x.val : L) := by
    rw [card_eq F K hquad, pow_two]
    exact congrArg (fun u : Lˣ => (u : L)) hs
  obtain ⟨z, hz⟩ := exists_unit_of_range e.toRingHom x.val
    ((pow_card_eq_iff_range e.toRingHom _).mp hv)
  have hnorm : z ∈ normOneUnits F K hquad := by
    rw [mem_normOneUnits, sigma_apply]
    apply e.toRingHom.injective
    rw [map_mul, map_pow, map_one]
    have hzv : e.toRingHom (z : K) = (x.val : L) :=
      congrArg (fun u : Lˣ => (u : L)) hz
    rw [hzv]
    have hi : (x.val ^ Nat.card F)⁻¹ = x.val := by
      apply Units.ext
      simpa only [inverseFrobenius_val, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val] using congrArg (fun u : Lˣ => (u : L)) hx
    exact congrArg (fun u : Lˣ => (u : L)) ((inv_eq_iff_mul_eq_one).mp hi)
  exact ⟨⟨z, hnorm⟩, Subtype.ext hz⟩

/-- The literal coefficient embedding of the actual norm-one determinant group. -/
def unitaryUnitsEquiv : normOneUnits F K hquad ≃*
    fixedTorus (inverseFrobenius F L) 1 :=
  MulEquiv.ofBijective (unitaryUnitsHom F L K hquad e)
    ⟨unitaryUnitsHom_injective F L K hquad e, unitaryUnitsHom_surjective F L K hquad e⟩

@[simp] theorem unitaryUnitsEquiv_val (x : normOneUnits F K hquad) :
    (unitaryUnitsEquiv F L K hquad e x).val =
      Units.map e.toRingHom.toMonoidHom x.val := rfl
end Unitary
end Feit.DeterminantScalarTorusR5
