import Feit.ConductorWidthInvLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! An involution of trace one produces an invariant subspace of dimension
coprime to the ambient dimension. This constructs linearization from actual
commuting projective operators, without an assumed extension. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def plusProjection (J : Module.End ℂ V) : Module.End ℂ V := (1 / 2 : ℂ) • (1 + J)

theorem involution_apply (J : Module.End ℂ V) (hJ : J * J = 1) (v : V) : J (J v) = v :=
  congrArg (fun f : Module.End ℂ V => f v) hJ

theorem plusProjection_idempotent (J : Module.End ℂ V) (hJ : J * J = 1) :
    IsIdempotentElem (plusProjection J) := by
  show plusProjection J * plusProjection J = plusProjection J
  ext v
  simp only [plusProjection, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.add_apply, Module.End.one_apply, map_smul, map_add, involution_apply J hJ]
  module

theorem mem_plusProjection_range (J : Module.End ℂ V) (hJ : J * J = 1) (v : V) :
    v ∈ LinearMap.range (plusProjection J) ↔ J v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    simp only [plusProjection, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, map_smul, map_add, involution_apply J hJ]
    module
  · intro hv
    refine ⟨v, ?_⟩
    simp only [plusProjection, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, hv]
    module

theorem plusProjection_rank [FiniteDimensional ℂ V]
    (J : Module.End ℂ V) (hJ : J * J = 1) (htr : LinearMap.trace ℂ V J = 1) :
    2 * Module.finrank ℂ (LinearMap.range (plusProjection J)) = Module.finrank ℂ V + 1 := by
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ (plusProjection_idempotent J hJ)).trace
  rw [plusProjection, map_smul, map_add, LinearMap.trace_one, htr] at ht
  change (1 / 2 : ℂ) * ((Module.finrank ℂ V : ℂ) + 1) =
    (Module.finrank ℂ (LinearMap.range (plusProjection J)) : ℂ) at ht
  have hc : (2 : ℂ) * (Module.finrank ℂ (LinearMap.range (plusProjection J)) : ℂ) =
      (Module.finrank ℂ V : ℂ) + 1 := by linear_combination -2 * ht
  exact_mod_cast hc

theorem plusProjection_coprime [FiniteDimensional ℂ V]
    (J : Module.End ℂ V) (hJ : J * J = 1) (htr : LinearMap.trace ℂ V J = 1) :
    (Module.finrank ℂ V).Coprime (Module.finrank ℂ (LinearMap.range (plusProjection J))) := by
  let m := Module.finrank ℂ V
  let n := Module.finrank ℂ (LinearMap.range (plusProjection J))
  have he : 2 * n = m + 1 := plusProjection_rank J hJ htr
  have hd : m.gcd n ∣ m + 1 := he ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right m n) 2
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_left (Nat.gcd_dvd_left m n)).mpr
    (by simpa only [Nat.add_comm] using hd))

theorem plusProjection_invariant (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) (v : V) :
    (u : Module.End ℂ V) v ∈ LinearMap.range (plusProjection J) ↔
      v ∈ LinearMap.range (plusProjection J) := by
  rw [mem_plusProjection_range J hJ, mem_plusProjection_range J hJ]
  have he : J ((u : Module.End ℂ V) v) = (u : Module.End ℂ V) (J v) :=
    congrArg (fun f : Module.End ℂ V => f v) hc.eq
  rw [he]
  exact (Module.End.isUnit_iff _).mp u.isUnit |>.injective.eq_iff

theorem exists_linearization_of_trace_one_involution {Q : Type*} [Monoid Q]
    [FiniteDimensional ℂ V] (a : Q → Q → ℂˣ) (P : Q → (Module.End ℂ V)ˣ)
    (hP : ∀ x y, P x * P y = scalarUnit (a x y) * P (x * y))
    (hP1 : P 1 = 1) (J : Module.End ℂ V) (hJ : J * J = 1)
    (htr : LinearMap.trace ℂ V J = 1) (hc : ∀ x, Commute J (P x : Module.End ℂ V)) :
    ∃ b : Q → ℂˣ, ∃ R : Representation ℂ Q V,
      b 1 = 1 ∧ ∀ x, R x = (b x : ℂ)⁻¹ • (P x : Module.End ℂ V) :=
  exists_linearization_of_invariant_coprime a P hP hP1
    (LinearMap.range (plusProjection J))
    (fun x v => plusProjection_invariant J hJ (P x) (hc x) v)
    (plusProjection_coprime J hJ htr)

end Feit.ConductorWidthWeil
