import Feit.FiniteCyclicVerification
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! Exact residue-unit indexing of finite cyclotomic character tests.
The modulus is positive, and the tested scalar is an m-th root of unity,
not merely an element of Q_m. This distinction matters for odd m.
No character-table values or enumerations are asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclotomicExponentTests

variable (m : ℕ) [NeZero m]

def exponentEquiv : (cyclotomicField m ≃ₐ[ℚ] cyclotomicField m) ≃* (ZMod m)ˣ :=
  IsCyclotomicExtension.autEquivPow (cyclotomicField m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

def automorphism : (ZMod m)ˣ ≃* (cyclotomicField m ≃ₐ[ℚ] cyclotomicField m) :=
  (exponentEquiv m).symm

theorem automorphism_zeta (u : (ZMod m)ˣ) :
    automorphism m u (IsCyclotomicExtension.zeta m ℚ (cyclotomicField m)) =
      IsCyclotomicExtension.zeta m ℚ (cyclotomicField m) ^ (u : ZMod m).val := by
  have he : (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)).autToPow ℚ
      (automorphism m u) = u := (exponentEquiv m).apply_symm_apply u
  rw [← (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)).autToPow_spec ℚ, he]

/-- Every m-th root, not just the chosen primitive root, has the stated
literal exponent action. -/
theorem automorphism_root (u : (ZMod m)ˣ) (z : cyclotomicField m) (hz : z ^ m = 1) :
    automorphism m u z = z ^ (u : ZMod m).val := by
  obtain ⟨j, _, rfl⟩ := (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)).eq_pow_of_pow_eq_one hz
  rw [map_pow, automorphism_zeta, pow_right_comm]

theorem scalar_mem (c : ℂˣ) (hc : c ^ m = 1) : (c : ℂ) ∈ cyclotomicField m :=
  mem_cyclotomicField_of_pow_eq_one (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hc)

/-- The exponent is an integer, so u-1 is meaningful even for modulus 1. -/
theorem automorphism_scalar_ratio (u : (ZMod m)ˣ) (c : ℂˣ) (hc : c ^ m = 1) :
    (automorphism m u ⟨(c : ℂ), scalar_mem m c hc⟩ : ℂ) / (c : ℂ) =
      ((c ^ ((u : ZMod m).val : ℤ) / c : ℂˣ) : ℂ) := by
  have hz : (⟨(c : ℂ), scalar_mem m c hc⟩ : cyclotomicField m) ^ m = 1 := by
    apply Subtype.ext
    change (c : ℂ) ^ m = 1
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hc
  rw [automorphism_root m u _ hz]
  simp only [IntermediateField.coe_pow, Units.val_div_eq_div_val, zpow_natCast,
    Units.val_pow_eq_pow_val]

theorem scalar_power_ratio (u : (ZMod m)ˣ) (c : ℂˣ) :
    c ^ ((u : ZMod m).val : ℤ) / c = c ^ (((u : ZMod m).val : ℤ) - 1) := by
  rw [zpow_sub, zpow_one, div_eq_mul_inv]

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (θ : Irr T) (X : CharacterExtensions T θ)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField m)
  (hX : ∀ g : E, X g ∈ cyclotomicField m) (h : E) (c : ℂˣ)

/-- The literal source exponent tests over the actual units modulo m.
Fixing K is tested for the actual indexed cyclotomic automorphism. -/
def ExponentTests : Prop :=
  ∀ u : (ZMod m)ˣ, automorphism m u ∈ (IntermediateField.restrict hK).fixingSubgroup →
    ∃ ℓ : E ⧸ T →* ℂˣ,
      (∀ g : E, (automorphism m u ⟨X g, hX g⟩ : ℂ) =
        (ℓ (QuotientGroup.mk' T g) : ℂ) * X g) ∧
      ℓ (QuotientGroup.mk' T h) = c ^ (((u : ZMod m).val : ℤ) - 1)

omit [Finite E] in
theorem finiteTests_of_exponentTests (hc : c ^ m = 1)
    (htest : ExponentTests m T θ X K hK hX h c) :
    FiniteCyclicVerification.FiniteTests T θ X K (cyclotomicField m) hK hX h c
      (scalar_mem m c hc) := by
  intro τ
  let u := exponentEquiv m τ.val
  have hu : automorphism m u = τ.val := (exponentEquiv m).symm_apply_apply τ.val
  obtain ⟨ℓ, hchar, hgen⟩ := htest u (by rw [hu]; exact τ.property)
  refine ⟨ℓ, ?_, ?_⟩
  · simpa only [hu] using hchar
  · rw [← hu, automorphism_scalar_ratio m u c hc, scalar_power_ratio, hgen]

omit [Finite E] in
theorem exponentTests_of_finiteTests (hc : c ^ m = 1)
    (htest : FiniteCyclicVerification.FiniteTests T θ X K (cyclotomicField m)
      hK hX h c (scalar_mem m c hc)) : ExponentTests m T θ X K hK hX h c := by
  intro u hu
  obtain ⟨ℓ, hchar, hgen⟩ := htest ⟨automorphism m u, hu⟩
  refine ⟨ℓ, hchar, ?_⟩
  apply Units.ext
  change (ℓ (QuotientGroup.mk' T h) : ℂ) = _
  change (ℓ (QuotientGroup.mk' T h) : ℂ) =
    (automorphism m u ⟨(c : ℂ), scalar_mem m c hc⟩ : ℂ) / (c : ℂ) at hgen
  rw [automorphism_scalar_ratio m u c hc, scalar_power_ratio] at hgen
  exact hgen

omit [Finite E] in
/-- Reindexing is an equivalence of the actual tests, not a one-way
enumeration assumption about the relevant automorphisms. -/
theorem exponentTests_iff_finiteTests (hc : c ^ m = 1) :
    ExponentTests m T θ X K hK hX h c ↔
      FiniteCyclicVerification.FiniteTests T θ X K (cyclotomicField m)
        hK hX h c (scalar_mem m c hc) :=
  ⟨finiteTests_of_exponentTests m T θ X K hK hX h c hc,
    exponentTests_of_finiteTests m T θ X K hK hX h c hc⟩

end Feit.FiniteCyclotomicExponentTests
