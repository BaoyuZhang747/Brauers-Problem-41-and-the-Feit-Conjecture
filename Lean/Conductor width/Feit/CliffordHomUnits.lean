import Feit.CliffordHom
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Invertible Clifford multiplicity-space operators

The literal action constructed in CliffordHom is bijective because its
products with the inverse-group-element operator are nonzero scalar maps.
This packages it into actual linear-map units, including on the quotient.
-/

namespace Feit.CliffordHom.Extension

open Feit.CommonLift

noncomputable section

variable {K V E F : Type*} [Field K] [Group V]
variable [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
variable {N : Subgroup V} [N.Normal] {ρ : Representation K N E}
variable (P : Extension N ρ) (W : Representation K V F)

/-- Both left and right inverse equations follow from the actual factor law. -/
theorem action_bijective (v : V) : Function.Bijective (P.action W v) := by
  let a : K := P.factor (QuotientGroup.mk' N v) (QuotientGroup.mk' N v⁻¹)
  let b : K := P.factor (QuotientGroup.mk' N v⁻¹) (QuotientGroup.mk' N v)
  have ha : a ≠ 0 := Units.ne_zero _
  have hb : b ≠ 0 := Units.ne_zero _
  constructor
  · intro h k heq
    have hleft := P.action_mul W v⁻¹ v
    simp only [inv_mul_cancel, P.action_one] at hleft
    change P.action W v⁻¹ * P.action W v = b⁻¹ • (1 : Module.End K _) at hleft
    calc
      h = b • P.action W v⁻¹ (P.action W v h) := by
        rw [← Module.End.mul_apply, hleft]
        simp [smul_smul, hb]
      _ = b • P.action W v⁻¹ (P.action W v k) := by rw [heq]
      _ = k := by
        rw [← Module.End.mul_apply, hleft]
        simp [smul_smul, hb]
  · intro h
    refine ⟨a • P.action W v⁻¹ h, ?_⟩
    have hright := P.action_mul W v v⁻¹
    simp only [mul_inv_cancel, P.action_one] at hright
    change P.action W v * P.action W v⁻¹ = a⁻¹ • (1 : Module.End K _) at hright
    rw [map_smul, ← Module.End.mul_apply, hright]
    simp [smul_smul, ha]

/-- The source action, now as a genuine invertible linear operator. -/
def actionUnit (v : V) : (Module.End K (Multiplicity (ρ := ρ) W))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofBijective (P.action W v) (P.action_bijective W v))

@[simp] theorem actionUnit_val (v : V) :
    (P.actionUnit W v : Module.End K _) = P.action W v := rfl

/-- The quotient operators are bijective, without dimension or irreducibility hypotheses. -/
theorem quotientAction_bijective (q : V ⧸ N) :
    Function.Bijective (P.quotientAction W q) :=
  P.action_bijective W (representative N ⊤ (fullCover (N := N)) q : V)

/-- The constructed inverse-factor projective representation on the genuine quotient. -/
def quotientUnit (q : V ⧸ N) : (Module.End K (Multiplicity (ρ := ρ) W))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofBijective (P.quotientAction W q) (P.quotientAction_bijective W q))

@[simp] theorem quotientUnit_val (q : V ⧸ N) :
    (P.quotientUnit W q : Module.End K _) = P.quotientAction W q := rfl

theorem quotientUnit_mk (v : V) :
    P.quotientUnit W (QuotientGroup.mk' N v) = P.actionUnit W v := by
  apply Units.ext
  exact P.quotientAction_mk W v

theorem quotientUnit_mul (q r : V ⧸ N) :
    (P.quotientUnit W q : Module.End K (Multiplicity (ρ := ρ) W)) *
      (P.quotientUnit W r : Module.End K (Multiplicity (ρ := ρ) W)) =
      ((P.factor q r : K)⁻¹) •
        (P.quotientUnit W (q * r) : Module.End K (Multiplicity (ρ := ρ) W)) :=
  P.quotientAction_mul W q r

@[simp] theorem quotientUnit_one : P.quotientUnit W 1 = 1 := by
  apply Units.ext
  exact P.quotientAction_one W

end
end Feit.CliffordHom.Extension
