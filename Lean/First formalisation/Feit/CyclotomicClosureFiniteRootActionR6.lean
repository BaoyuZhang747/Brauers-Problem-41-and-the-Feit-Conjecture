import Feit.SourceScalarGaloisPowerR5
import Feit.LinearCharacterGalois

/-! Finite-root exponents for the manuscript's actual coefficient field.
An automorphism of cyclotomicClosure acts by one derived coprime exponent
on the roots of any fixed positive order. The same exponent acts on genuine
finite linear characters and on the unchanged source-psi torus pairing.
No automorphism of all complex numbers is chosen or assumed. Order one is
allowed, with exponent zero. This is a finite-root/linear-character adapter;
the complex-automorphism Green covariance theorem does not automatically
become a cyclotomicClosure covariance theorem from this adapter alone. -/

noncomputable section
namespace Feit.CyclotomicClosureFiniteRootActionR6

theorem exists_root_power_action (N : ℕ) (hN : 0 < N)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    ∃ u : ℕ, u < N ∧ u.Coprime N ∧
      ∀ z : cyclotomicClosure, z ^ N = 1 → τ z = z ^ u := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ cyclotomicClosure
    (Set.mem_univ N) hN.ne'
  have hτζ : IsPrimitiveRoot (τ ζ) N := hζ.map_of_injective τ.injective
  obtain ⟨u, hu, heq⟩ := hζ.eq_pow_of_pow_eq_one hτζ.pow_eq_one
  refine ⟨u, hu, (hζ.pow_iff_coprime hN u).mp (heq ▸ hτζ), ?_⟩
  intro z hz
  obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← heq, ← pow_mul, ← pow_mul, Nat.mul_comm]

def exponent (N : ℕ) (hN : 0 < N)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℕ :=
  Classical.choose (exists_root_power_action N hN τ)

theorem exponent_lt (N : ℕ) (hN : 0 < N)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : exponent N hN τ < N :=
  (Classical.choose_spec (exists_root_power_action N hN τ)).1

theorem exponent_coprime (N : ℕ) (hN : 0 < N)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : (exponent N hN τ).Coprime N :=
  (Classical.choose_spec (exists_root_power_action N hN τ)).2.1

theorem exponent_apply (N : ℕ) (hN : 0 < N)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (z : cyclotomicClosure) (hz : z ^ N = 1) : τ z = z ^ exponent N hN τ :=
  (Classical.choose_spec (exists_root_power_action N hN τ)).2.2 z hz

def rootInClosure (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : z ^ N = 1) :
    cyclotomicClosure :=
  ⟨z, cyclotomicField_le_closure hN (mem_cyclotomicField_of_pow_eq_one hz)⟩

theorem exponent_root_coe (N : ℕ) (hN : 0 < N)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (z : ℂ) (hz : z ^ N = 1) :
    (τ (rootInClosure N hN z hz) : ℂ) = z ^ exponent N hN τ := by
  have hr : rootInClosure N hN z hz ^ N = 1 := Subtype.ext hz
  exact congrArg (fun x : cyclotomicClosure => (x : ℂ)) (exponent_apply N hN τ _ hr)

theorem coefficient_eq_power {G : Type*} [Group G] [Finite G]
    (N : ℕ) (hN : 0 < N) (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : G →* ℂˣ) (hell : ∀ g, (ell g : ℂ) ^ N = 1) :
    LinearCharacterGalois.coefficient τ ell = ell ^ exponent N hN τ := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  have hp : (LinearCharacterGalois.closure ell g : cyclotomicClosure) ^ N = 1 := by
    apply Subtype.ext
    simpa only [IntermediateField.coe_pow, LinearCharacterGalois.closure_coe,
      OneMemClass.coe_one] using hell g
  have hv := congrArg (fun x : cyclotomicClosure => (x : ℂ))
    (exponent_apply N hN τ (LinearCharacterGalois.closure ell g) hp)
  simpa only [LinearCharacterGalois.coefficient_coe, IntermediateField.coe_pow,
    LinearCharacterGalois.closure_coe, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val] using hv

open FiniteTorusCharacterFourierR3 SourceScalarDeterminantBridgeR5
open SourceScalarGaloisPowerR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d) [Finite (fixedTorus φ d)]

theorem pairing_coefficient_power (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (s : fixedTorus φ d) :
    LinearCharacterGalois.coefficient τ (dualCharacter F L p ψ φ Q hφ hQ d hd s) =
      dualCharacter F L p ψ φ Q hφ hQ d hd
        (s ^ exponent (Q ^ d - 1).natAbs (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ) := by
  rw [coefficient_eq_power (Q ^ d - 1).natAbs
    (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ
    (dualCharacter F L p ψ φ Q hφ hQ d hd s)
    (pairing_value_pow_order F L p ψ φ Q hφ hQ d hd s)]
  exact (map_pow (dualCharacter F L p ψ φ Q hφ hQ d hd) s _).symm

theorem source_psi_coefficient_power (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (s : fixedTorus φ d) :
    (τ (LinearCharacterGalois.closure
      (SourceScalarTorusConventionR4.character L p
        (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ d hd) s) : ℂ) =
      ((ψ (s.val ^ exponent (Q ^ d - 1).natAbs
        (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ)).val : ℂ) := by
  let ell := SourceScalarTorusConventionR4.character L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ d hd
  have hp (x : fixedTorus φ d) : (ell x : ℂ) ^ (Q ^ d - 1).natAbs = 1 := by
    have he := congrArg (fun y : fixedTorus φ d => (ell y : ℂ))
      (fixedTorus_pow_order L φ Q hφ d x)
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using he
  have hc := congrArg (fun xi : fixedTorus φ d →* ℂˣ => (xi s : ℂ))
    (coefficient_eq_power (Q ^ d - 1).natAbs
      (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ ell hp)
  change (τ (LinearCharacterGalois.closure ell s) : ℂ) = _
  simpa only [ell, LinearCharacterGalois.coefficient_coe, MonoidHom.pow_apply,
    SourceFiniteFieldConventionR5.source_character_eq_psi, map_pow,
    Subgroup.coe_pow, Units.val_pow_eq_pow_val] using hc

end Feit.CyclotomicClosureFiniteRootActionR6
