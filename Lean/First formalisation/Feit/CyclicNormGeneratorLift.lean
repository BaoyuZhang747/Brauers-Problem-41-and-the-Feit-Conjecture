import Feit.CyclicNormGaloisRestriction
import Feit.CyclotomicNormGalois

/-! The constructed relative cyclotomic generator has an actual lift to
the roots-of-unity closure fixing the prescribed base field. Its action
on every BF-th root is retained literally, with no choice of root convention. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormGeneratorLift

theorem restriction_power (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (τ : (IntermediateField.restrict hKE).fixingSubgroup)
    (hστ : CyclicNormGaloisRestriction.restriction K E hKE hE σ = τ)
    (z : E) (n : ℕ) (hz : τ.val z = z ^ n) :
    σ.val (IntermediateField.inclusion hE z) = (IntermediateField.inclusion hE z) ^ n := by
  calc
    σ.val (IntermediateField.inclusion hE z) =
        IntermediateField.inclusion hE
          ((CyclicNormGaloisRestriction.restriction K E hKE hE σ).val z) :=
      (CyclicNormGaloisRestriction.restriction_commutes K E hKE hE σ z).symm
    _ = IntermediateField.inclusion hE (τ.val z) :=
      congrArg (fun δ : (IntermediateField.restrict hKE).fixingSubgroup =>
        IntermediateField.inclusion hE (δ.val z)) hστ
    _ = IntermediateField.inclusion hE (z ^ n) := congrArg (IntermediateField.inclusion hE) hz
    _ = (IntermediateField.inclusion hE z) ^ n := map_pow _ _ _

variable (a : ℕ) {B p : ℕ} [NeZero B] [NeZero p]
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)

omit [NeZero B] [NeZero p] in
theorem base_le : cyclotomicField (B * p) ≤ cyclotomicField (B * 2 ^ a * p) :=
  cyclotomicField_le_of_dvd (CyclotomicNormUnit.carrier_base_dvd B p a)

theorem ambient_le : cyclotomicField (B * 2 ^ a * p) ≤ cyclotomicClosure :=
  cyclotomicField_le_closure (NeZero.pos (B * 2 ^ a * p))

/-- An individual lift of the explicitly constructed finite generator. -/
def generator :
    (IntermediateField.restrict ((base_le a (B := B) (p := p)).trans
      (ambient_le a))).fixingSubgroup :=
  Classical.choose (CyclicNormGaloisRestriction.restriction_surjective
    (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
    (base_le a) (ambient_le a) (CyclotomicNormUnit.relativeGenerator a hfour hp hBp))

theorem generator_restriction :
    CyclicNormGaloisRestriction.restriction
      (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
      (base_le a) (ambient_le a) (generator a hfour hp hBp) =
        CyclotomicNormUnit.relativeGenerator a hfour hp hBp :=
  Classical.choose_spec (CyclicNormGaloisRestriction.restriction_surjective
    (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
    (base_le a) (ambient_le a) (CyclotomicNormUnit.relativeGenerator a hfour hp hBp))

theorem generator_generates :
    Subgroup.zpowers (CyclicNormGaloisRestriction.restriction
      (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
      (base_le a) (ambient_le a) (generator a hfour hp hBp)) = ⊤ := by
  rw [generator_restriction]
  exact CyclotomicNormUnit.relativeGenerator_generates a hfour hp hBp

omit [NeZero B] [NeZero p] in
theorem root_mem_ambient {ζ : cyclotomicClosure} (hζ : ζ ^ (B * 2 ^ a) = 1) :
    (ζ : ℂ) ∈ cyclotomicField (B * 2 ^ a * p) := by
  apply cyclotomicField_le_of_dvd (dvd_mul_right (B * 2 ^ a) p)
  exact mem_cyclotomicField_of_pow_eq_one
    (congrArg (fun x : cyclotomicClosure => (x : ℂ)) hζ)

theorem lift_apply_root
    (σ : (IntermediateField.restrict ((base_le a (B := B) (p := p)).trans
      (ambient_le a))).fixingSubgroup)
    (hσ : CyclicNormGaloisRestriction.restriction
      (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
      (base_le a) (ambient_le a) σ = CyclotomicNormUnit.relativeGenerator a hfour hp hBp)
    {ζ : cyclotomicClosure} (hζ : ζ ^ (B * 2 ^ a) = 1) :
    σ.val ζ = ζ ^ (1 + B) := by
  let z : cyclotomicField (B * 2 ^ a * p) := ⟨(ζ : ℂ), root_mem_ambient a (B := B) (p := p) hζ⟩
  have hz : z ^ (B * 2 ^ a) = 1 := by
    apply Subtype.ext
    exact congrArg (fun x : cyclotomicClosure => (x : ℂ)) hζ
  have he := restriction_power
    (cyclotomicField (B * p)) (cyclotomicField (B * 2 ^ a * p))
    (base_le a) (ambient_le a) σ
    (CyclotomicNormUnit.relativeGenerator a (B := B) (p := p) hfour hp hBp)
    hσ z (1 + B)
    (CyclotomicNormUnit.relativeGenerator_apply_root a (B := B) (p := p) hfour hp hBp (ζ := z) hz)
  have hzζ : IntermediateField.inclusion (ambient_le a (B := B) (p := p)) z = ζ :=
    Subtype.ext rfl
  exact (congrArg σ.val hzζ).symm.trans
    (he.trans (congrArg (fun t : cyclotomicClosure => t ^ (1 + B)) hzζ))

theorem generator_apply_root {ζ : cyclotomicClosure} (hζ : ζ ^ (B * 2 ^ a) = 1) :
    (generator a hfour hp hBp).val ζ = ζ ^ (1 + B) :=
  lift_apply_root a hfour hp hBp (generator a hfour hp hBp)
    (generator_restriction a hfour hp hBp) hζ

theorem generator_ratio (t : cyclotomicClosureˣ)
    (ht : (t : cyclotomicClosure) ^ (B * 2 ^ a) = 1) :
    (generator a hfour hp hBp).val (t : cyclotomicClosure) / t =
      (t : cyclotomicClosure) ^ B := by
  rw [generator_apply_root a hfour hp hBp ht, pow_add, pow_one,
    mul_div_cancel_left₀ _ t.ne_zero]

end Feit.CyclicNormGeneratorLift
