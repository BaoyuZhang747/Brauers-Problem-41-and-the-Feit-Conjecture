import Feit.VirtualDeterminantCorrection
import Mathlib.Data.Int.GCD

/-! Signed coprime-degree determinant correction for manuscript exc:coprime-virtual.
The correcting line is constructed from the actual integral virtual character,
before any coefficient automorphism. No positivity of the virtual degree is used. -/
noncomputable section
namespace Feit.CoprimeVirtualDeterminantR11
open VirtualCharacter
variable {E : Type*} [Group E] [Finite E]

/-- Bezout inversion of any signed degree on actual finite quotient characters. -/
theorem line_degree_inverse (d : ℤ) (hd : d.natAbs.Coprime (Nat.card E))
    (a : E →* ℂˣ) : a ^ (d * Int.gcdA d (Nat.card E)) = a := by
  have he : (1 : ℤ) = d * Int.gcdA d (Nat.card E) +
      (Nat.card E : ℤ) * Int.gcdB d (Nat.card E) := by
    simpa only [Int.gcd_def, Int.natAbs_natCast, hd, Nat.cast_one] using
      Int.gcd_eq_gcd_ab d (Nat.card E)
  have ha : a ^ Nat.card E = 1 := by
    ext x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow,
      pow_card_eq_one', map_one]
  apply MonoidHom.ext
  intro x
  change (a x) ^ (d * Int.gcdA d (Nat.card E)) = a x
  have hx : (a x) ^ Nat.card E = 1 := DFunLike.congr_fun ha x
  calc
    (a x) ^ (d * Int.gcdA d (Nat.card E)) =
        (a x) ^ (d * Int.gcdA d (Nat.card E) +
          (Nat.card E : ℤ) * Int.gcdB d (Nat.card E)) := by
      rw [zpow_add, zpow_mul (a x) (Nat.card E : ℤ), zpow_natCast, hx, one_zpow, mul_one]
    _ = a x := by rw [← he, zpow_one]

/-- One explicit line, independent of the later coefficient automorphism. -/
def correction (v : VirtualCharacter E) : E →* ℂˣ :=
  determinant v ^ Int.gcdA (degree v) (Nat.card E)

/-- The line inherits exactly the prescribed virtual return after coprime inversion. -/
theorem correction_return (hE : BrauerRealisationInput E)
    (v : VirtualCharacter E) (hv : (degree v).natAbs.Coprime (Nat.card E))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (a : E →* ℂˣ)
    (hreturn : galois hE σ v = twist v a) :
    LinearCharacterGalois.coefficient σ (correction v) = correction v * a := by
  have hp : LinearCharacterGalois.coefficient σ
        (determinant v ^ Int.gcdA (degree v) (Nat.card E)) =
      (LinearCharacterGalois.coefficient σ (determinant v)) ^
        Int.gcdA (degree v) (Nat.card E) :=
    map_zpow (LinearCharacterGalois.coefficientAut σ) _ _
  rw [correction, hp, ← determinant_galois_eq_coefficient hE, hreturn,
    determinant_twist]
  apply MonoidHom.ext
  intro x
  change ((a x) ^ degree v * determinant v x) ^
      Int.gcdA (degree v) (Nat.card E) =
    (determinant v x) ^ Int.gcdA (degree v) (Nat.card E) * a x
  have hx := DFunLike.congr_fun (line_degree_inverse (degree v) hv a) x
  change (a x) ^ (degree v * Int.gcdA (degree v) (Nat.card E)) = a x at hx
  rw [mul_zpow, ← zpow_mul, hx]
  exact mul_comm _ _

variable {A : Type*} [Group A] [Finite A]

/-- The actual corrected irreducible character has the requested return.
The remaining manuscript adapter must construct the extension and virtual
quotient character from its original hypotheses. -/
theorem corrected_return (hA : BrauerRealisationInput A) (hE : BrauerRealisationInput E)
    (π : A →* E) (X0 : Irr A) (v : VirtualCharacter E)
    (hv : (degree v).natAbs.Coprime (Nat.card E))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u t : E →* ℂˣ)
    (hX : Irr.galoisConjugate hA σ X0 = X0.twist (u.comp π))
    (hreturn : galois hE σ v = twist v (u⁻¹ * t)) :
    Irr.galoisConjugate hA σ (X0.twist ((correction v).comp π)) =
      (X0.twist ((correction v).comp π)).twist (t.comp π) := by
  rw [LinearCharacterGalois.galoisConjugate_twist, hX,
    LinearCharacterGalois.coefficient_comp,
    correction_return hE v hv σ (u⁻¹ * t) hreturn,
    Irr.twist_twist, Irr.twist_twist]
  congr 1
  ext x
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply,
    Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

end Feit.CoprimeVirtualDeterminantR11
