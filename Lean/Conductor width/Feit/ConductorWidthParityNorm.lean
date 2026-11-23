import Feit.ConductorWidthParityLin

/-! Canonical determinant normalization for every operator commuting with
a trace-one involution. The scalar weight is exactly one because twice the
plus-space dimension is the ambient dimension plus one. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension InvariantCharacterIntertwiners

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def plusUnit (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    (Module.End ℂ (LinearMap.range (plusProjection J)))ˣ :=
  restrictedUnit (LinearMap.range (plusProjection J)) u (plusProjection_invariant J hJ u hc)

def parityRatio (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) : ℂˣ :=
  determinant (plusUnit J hJ u hc) ^ 2 / determinant u

def ParityNormalized (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) : Prop :=
  parityRatio J hJ u hc = 1

theorem commute_scalar_mul (J : Module.End ℂ V) (c : ℂˣ)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    Commute J ((scalarUnit c * u : (Module.End ℂ V)ˣ) : Module.End ℂ V) := by
  change J * ((c : ℂ) • (1 : Module.End ℂ V) * u.val) =
    ((c : ℂ) • (1 : Module.End ℂ V) * u.val) * J
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, hc.eq]

theorem plusUnit_scalar (J : Module.End ℂ V) (hJ : J * J = 1)
    (c : ℂˣ) (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    plusUnit J hJ (scalarUnit c * u) (commute_scalar_mul J c u hc) =
      scalarUnit c * plusUnit J hJ u hc := by
  apply Units.ext
  ext v
  rfl

theorem determinant_scalarUnit (c : ℂˣ) :
    determinant (scalarUnit (V := V) c) = c ^ Module.finrank ℂ V := by
  apply Units.ext
  simp only [determinant_coe, scalarUnit_coe, LinearMap.det_smul, map_one,
    mul_one, Units.val_pow_eq_pow_val]

theorem parityRatio_scalar (J : Module.End ℂ V) (hJ : J * J = 1)
    (htr : LinearMap.trace ℂ V J = 1) (c : ℂˣ)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    parityRatio J hJ (scalarUnit c * u) (commute_scalar_mul J c u hc) =
      c * parityRatio J hJ u hc := by
  rw [parityRatio, plusUnit_scalar J hJ c u hc, map_mul, map_mul, determinant_scalarUnit,
    determinant_scalarUnit, mul_pow, ← pow_mul]
  rw [Nat.mul_comm _ 2, plusProjection_rank J hJ htr, pow_succ]
  unfold parityRatio
  rw [mul_div_mul_comm]
  simp only [mul_div_cancel_left]

theorem plusUnit_mul (J : Module.End ℂ V) (hJ : J * J = 1)
    (u v : (Module.End ℂ V)ˣ)
    (hu : Commute J (u : Module.End ℂ V)) (hv : Commute J (v : Module.End ℂ V)) :
    plusUnit J hJ (u * v) (hu.mul_right hv) = plusUnit J hJ u hu * plusUnit J hJ v hv := by
  apply Units.ext
  ext x
  rfl

theorem parityRatio_mul (J : Module.End ℂ V) (hJ : J * J = 1)
    (u v : (Module.End ℂ V)ˣ)
    (hu : Commute J (u : Module.End ℂ V)) (hv : Commute J (v : Module.End ℂ V)) :
    parityRatio J hJ (u * v) (hu.mul_right hv) =
      parityRatio J hJ u hu * parityRatio J hJ v hv := by
  simp only [parityRatio, plusUnit_mul J hJ u v hu hv, map_mul, mul_pow, mul_div_mul_comm]

theorem parityRatio_one (J : Module.End ℂ V) (hJ : J * J = 1) :
    parityRatio J hJ 1 (Commute.one_right J) = 1 := by
  have hp : plusUnit J hJ 1 (Commute.one_right J) = 1 := by
    apply Units.ext
    ext v
    rfl
  simp [parityRatio, hp]

def normalizeParityUnit (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    (Module.End ℂ V)ˣ := scalarUnit ((parityRatio J hJ u hc)⁻¹) * u

theorem normalizeParityUnit_commute (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    Commute J (normalizeParityUnit J hJ u hc : Module.End ℂ V) :=
  commute_scalar_mul J _ u hc

theorem normalizeParityUnit_normalized (J : Module.End ℂ V) (hJ : J * J = 1)
    (htr : LinearMap.trace ℂ V J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    ParityNormalized J hJ (normalizeParityUnit J hJ u hc)
      (normalizeParityUnit_commute J hJ u hc) := by
  unfold ParityNormalized normalizeParityUnit
  rw [parityRatio_scalar J hJ htr _ u hc, inv_mul_cancel]

theorem eq_of_scalar_of_parityNormalized (J : Module.End ℂ V) (hJ : J * J = 1)
    (htr : LinearMap.trace ℂ V J = 1) (u v : (Module.End ℂ V)ˣ)
    (hu : Commute J (u : Module.End ℂ V)) (hv : Commute J (v : Module.End ℂ V))
    (hnu : ParityNormalized J hJ u hu) (hnv : ParityNormalized J hJ v hv)
    (c : ℂˣ) (he : u = scalarUnit c * v) : u = v := by
  subst u
  have hr := parityRatio_scalar J hJ htr c v hv
  rw [hnu, hnv, mul_one] at hr
  have hc : c = 1 := hr.symm
  rw [hc, map_one, one_mul]

end Feit.ConductorWidthWeil
