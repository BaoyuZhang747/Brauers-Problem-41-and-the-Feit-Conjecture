import Feit.ConductorWidthThielGroup

/-! Normal-form existence for the original A-indexed Thiel group.
An ambient scalar sign is allowed in the upper bound, without adding -I
to the original generators or asserting normal-form uniqueness. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Thiel
open Monomial
variable (m : ℕ) [NeZero m]

private theorem regroup_factors {M : Type*} [CommMonoid M] (e d u v sc sa st : M) :
    (e * u * (sc * sa)) * (d * v * st) = (e * d * sc) * (u * v) * (sa * st) := by
  ac_rfl

def normalForm (δ : QuadraticSigns) (k : ZMod m) (ε : Sign m) (b : Index m) : Ambient m :=
  ⟨fun a => signInclusion m δ * cyclicAddChar m (k * (a.val : ZMod m)) *
      signInclusion m (ε a), b⟩

theorem normalForm_mul (δ γ : QuadraticSigns) (j k : ZMod m)
    (ε η : Sign m) (b c : Index m) :
    normalForm m δ j ε b * normalForm m γ k η c =
      normalForm m (δ * γ * ε c) (j * (c.val : ZMod m) + k) (ε * η) (b * c) := by
  apply PermutationWreathProduct.ext
  · funext a
    simp only [normalForm, PermutationWreathProduct.mul_left, regularAction_apply,
      Subgroup.coe_mul, Units.val_mul, mul_add, add_mul, AddChar.map_add_eq_mul,
      map_mul, MonoidHom.mul_apply]
    rw [mul_assoc j (c.val : ZMod m) (a.val : ZMod m)]
    exact regroup_factors _ _ _ _ _ _ _
  · rfl

@[simp] theorem normalForm_one : normalForm m 1 0 1 1 = 1 := by
  ext a <;> simp [normalForm, AddChar.map_zero_eq_one]

theorem normalForm_inv (δ : QuadraticSigns) (k : ZMod m) (ε : Sign m) (b : Index m) :
    (normalForm m δ k ε b)⁻¹ =
      normalForm m (δ⁻¹ * ε b) (-(k * ((b⁻¹).val : ZMod m))) ε⁻¹ b⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [normalForm_mul]
  have he : (δ⁻¹ * ε b) * δ * ε⁻¹ b = 1 := by simp [mul_assoc, mul_left_comm]
  have hk : -(k * ((b⁻¹).val : ZMod m)) * (b.val : ZMod m) + k = 0 := by
    rw [neg_mul, mul_assoc]
    change -(k * (((b.val)⁻¹ : (ZMod m)ˣ) * (b.val : ZMod m))) + k = 0
    rw [Units.inv_mul, mul_one, neg_add_cancel]
  rw [he, hk, inv_mul_cancel, inv_mul_cancel, normalForm_one]

def normalForms : Subgroup (Ambient m) where
  carrier := {x | ∃ δ k ε b, x = normalForm m δ k ε b}
  one_mem' := ⟨1, 0, 1, 1, (normalForm_one m).symm⟩
  mul_mem' := by
    rintro x y ⟨δ, j, ε, b, rfl⟩ ⟨γ, k, η, c, rfl⟩
    exact ⟨δ * γ * ε c, j * (c.val : ZMod m) + k, ε * η, b * c,
      normalForm_mul m δ γ j k ε η b c⟩
  inv_mem' := by
    rintro x ⟨δ, k, ε, b, rfl⟩
    exact ⟨δ⁻¹ * ε b, -(k * ((b⁻¹).val : ZMod m)), ε⁻¹, b⁻¹,
      normalForm_inv m δ k ε b⟩

theorem group_le_normalForms : group m ≤ normalForms m := by
  apply (Subgroup.closure_le _).mpr
  rintro x (rfl | ⟨ε, rfl⟩ | ⟨b, rfl⟩)
  · refine ⟨1, 1, 1, 1, ?_⟩
    ext a <;> simp [normalForm, X, cyclicAddChar_apply]
  · refine ⟨1, 0, ε, 1, ?_⟩
    ext a <;> simp [normalForm, D, AddChar.map_zero_eq_one]
  · refine ⟨1, 0, 1, b, ?_⟩
    ext a <;> simp [normalForm, P, AddChar.map_zero_eq_one]

theorem exists_normalForm (x : group m) :
    ∃ δ k ε b, (x : Ambient m) = normalForm m δ k ε b :=
  group_le_normalForms m x.property

theorem normalForm_one_sign_eq (k : ZMod m) (ε : Sign m) (b : Index m) :
    normalForm m 1 k ε b = P m b * X m ^ k.val * D m ε := by
  have hp : X m ^ k.val = PermutationWreathProduct.baseEmbedding
      (fun a : Index m => (cyclotomicRoot m ^ (a.val : ZMod m).val) ^ k.val) :=
    (map_pow (PermutationWreathProduct.baseEmbedding (rho := regularAction (Index m)))
      (fun a : Index m => cyclotomicRoot m ^ (a.val : ZMod m).val) k.val).symm
  rw [hp]
  apply PermutationWreathProduct.ext
  · funext a
    simp only [normalForm, P, D, PermutationWreathProduct.mul_left,
      PermutationWreathProduct.mul_right, PermutationWreathProduct.baseEmbedding_left,
      PermutationWreathProduct.baseEmbedding_right,
      PermutationWreathProduct.permutationEmbedding_left,
      PermutationWreathProduct.permutationEmbedding_right,
      map_one, Pi.one_apply, regularAction_apply, one_mul, mul_one]
    rw [cyclicAddChar_mul]
    rfl
  · simp [normalForm, P, D]

theorem normalForm_one_sign_mem (k : ZMod m) (ε : Sign m) (b : Index m) :
    normalForm m 1 k ε b ∈ group m := by
  rw [normalForm_one_sign_eq]
  exact (group m).mul_mem ((group m).mul_mem (P_mem m b) ((group m).pow_mem (X_mem m) _))
    (D_mem m ε)

end Feit.ConductorWidth.Thiel
