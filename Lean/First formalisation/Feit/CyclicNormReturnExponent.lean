import Feit.CyclicNormGeneratorLift
import Feit.CyclicNormMatchingReturns

/-! Select the carrier exponent from the actual return of the prescribed
extension. Every coefficient return is then the literal Kummer line of
that single selected root power. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormReturnExponent

variable (a : ℕ) {B p : ℕ} [NeZero B] [NeZero p]
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (B * 2 ^ a))

def rootUnit : cyclotomicClosureˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne (B * 2 ^ a)))

theorem root_power_mem_base (m j : ℕ) :
    (((rootUnit a hζ ^ j : cyclotomicClosureˣ) : cyclotomicClosure) ^ (2 ^ a * m) : ℂ) ∈
      cyclotomicField (B * p) := by
  apply cyclotomicField_le_of_dvd (dvd_mul_right B p)
  apply mem_cyclotomicField_of_pow_eq_one
  have he : ((ζ ^ j) ^ (2 ^ a * m)) ^ B = 1 := by
    rw [← pow_mul, ← pow_mul]
    have he : j * (2 ^ a * m * B) = (B * 2 ^ a) * (j * m) := by ring
    rw [he, pow_mul, hζ.pow_eq_one, one_pow]
  exact congrArg (fun x : cyclotomicClosure => (x : ℂ)) he

theorem root_power_mem_ambient (j : ℕ) :
    ((rootUnit a hζ ^ j : cyclotomicClosureˣ) : ℂ) ∈
      cyclotomicField (B * 2 ^ a * p) :=
  (cyclotomicField (B * 2 ^ a * p)).pow_mem
    (CyclicNormGeneratorLift.root_mem_ambient a hζ.pow_eq_one) j

theorem generator_complexRatio (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (j : ℕ) :
    (CyclotomicKummerCocycle.complexRatio (rootUnit a hζ ^ j)
      (CyclicNormGeneratorLift.generator a hfour hp hBp).val : ℂ) =
        ((ζ : ℂ) ^ B) ^ j := by
  change ((CyclotomicKummerCocycle.ratio (rootUnit a hζ ^ j)
    (CyclicNormGeneratorLift.generator a hfour hp hBp).val : cyclotomicClosure) : ℂ) = _
  rw [CyclotomicKummerCocycle.ratio_val, Units.val_pow_eq_pow_val, map_pow,
    ← div_pow, CyclicNormGeneratorLift.generator_ratio a hfour hp hBp
      (rootUnit a hζ) hζ.pow_eq_one]
  rfl

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (X : CharacterExtensions N θ) (hA : BrauerRealisationInput A)
    (φ : A) (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N φ))
    (m : ℕ) (hcard : Nat.card (A ⧸ N) = 2 ^ a * m)
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (hθ : θ.field ≤ cyclotomicField (B * p))

include hfour hp hBp in
/-- No chosen coefficient return is supplied: the exponent is selected
from the actual prescribed character, and the equality holds for all
automorphisms fixing the actual base cyclotomic field. -/
theorem exists_exponent
    (hX : X.val.field ≤ cyclotomicField (B * 2 ^ a * p))
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (φ ^ (2 ^ a)) : Subgroup A),
      X (b : A) ∈ cyclotomicField (B * p)) :
    ∃ j : Fin (2 ^ a),
      CyclicNormExtensionReturns.returnLine N θ X (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a)) hθ hA =
      CyclotomicKummerCocycle.line hgen (cyclotomicField (B * p))
        ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
        (rootUnit a hζ ^ (j : ℕ))
        (by rw [hcard]; exact root_power_mem_base a hζ m (j : ℕ)) := by
  let τ := CyclicNormGeneratorLift.generator a hfour hp hBp
  let hK := (CyclicNormGeneratorLift.base_le a (B := B) (p := p)).trans
    (CyclicNormGeneratorLift.ambient_le a)
  have hr := CyclicNormExtensionReturns.returnLine_generator_pow N θ X
    (cyclotomicField (B * p)) hK hθ hA
    (N ⊔ Subgroup.zpowers (φ ^ (2 ^ a))) le_sup_left hvalues φ (2 ^ a)
    ((show Subgroup.zpowers (φ ^ (2 ^ a)) ≤
      N ⊔ Subgroup.zpowers (φ ^ (2 ^ a)) from le_sup_right)
        (Subgroup.mem_zpowers _)) τ
  have hroot : IsPrimitiveRoot ((ζ : ℂ) ^ B) (2 ^ a) := by
    have h := hζ.pow_of_dvd (NeZero.ne B) (dvd_mul_right B (2 ^ a))
    have h' : IsPrimitiveRoot (ζ ^ B) (2 ^ a) := by
      simpa only [Nat.mul_div_cancel_left _ (NeZero.pos B)] using h
    exact h'.map_of_injective (f := cyclotomicClosure.subtype) Subtype.val_injective
  obtain ⟨j, hj, he⟩ := hroot.eq_pow_of_pow_eq_one
    (congrArg (fun z : ℂˣ => (z : ℂ)) hr)
  refine ⟨⟨j, hj⟩, ?_⟩
  apply CyclicNormMatchingReturns.returnLine_eq_kummer N θ X
    (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
    (CyclicNormGeneratorLift.base_le a) (CyclicNormGeneratorLift.ambient_le a) hθ hA
    hgen (rootUnit a hζ ^ j) _ hX (root_power_mem_ambient a hζ j) τ
    (CyclicNormGeneratorLift.generator_generates a hfour hp hBp)
  apply Units.ext
  exact he.symm.trans (generator_complexRatio a hζ hfour hp hBp j).symm

end Feit.CyclicNormReturnExponent
