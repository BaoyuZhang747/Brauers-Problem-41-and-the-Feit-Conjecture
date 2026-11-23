import Feit.G2PrincipalSimpleSwapR27
import Feit.HeckeBlockRangeCorrectionR14

/-! Literal multiplicity coordinates for either actual two-dimensional G2
block. Matrix units construct the whole block from its e00 range; neither
semisimplicity, a tensor decomposition, nor a full commutant is assumed. -/
noncomputable section
namespace Feit.G2PrincipalBlockMultiplicityR27
open Feit.G2PrincipalSplitR27 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeMatricesR26
open scoped Matrix

def block : Bool → Mat → SplitTarget
  | false, M => (0, M, 0)
  | true, M => (0, 0, M)

theorem block_mul (b : Bool) (M N : Mat) : block b (M * N) = block b M * block b N := by
  cases b <;> simp [block]

def blockLinear (b : Bool) : Mat →ₗ[ℚ] SplitTarget where
  toFun := block b
  map_add' M N := by cases b <;> simp [block]
  map_smul' r M := by cases b <;> simp [block]

def unitMatrix (a b : Fin 2) : Mat := Matrix.single a b 1

theorem unitMatrix_mul (a b c d : Fin 2) :
    unitMatrix a b * unitMatrix c d = if b = c then unitMatrix a d else 0 := by
  by_cases h : b = c
  · subst c; simp [unitMatrix]
  · simp [unitMatrix, h, Matrix.single_mul_single_of_ne]

theorem diagonal_sum : unitMatrix 0 0 + unitMatrix 1 1 = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unitMatrix, Matrix.single, Matrix.one_apply]

theorem mul_unit00 (M : Mat) :
    M * unitMatrix 0 0 = M 0 0 • unitMatrix 0 0 + M 1 0 • unitMatrix 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitMatrix, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_unit10 (M : Mat) :
    M * unitMatrix 1 0 = M 0 1 • unitMatrix 0 0 + M 1 1 • unitMatrix 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitMatrix, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (hq : 1 < q) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)

def productAction : SplitTarget →ₐ[ℚ] Module.End ℚ V :=
  ρ.comp (splitEquiv q hq).symm.toAlgHom

def component (b : Bool) : Mat →ₗ[ℚ] Module.End ℚ V :=
  (productAction q hq ρ).toLinearMap.comp (blockLinear b)

theorem component_apply (b : Bool) (M : Mat) :
    component q hq ρ b M = productAction q hq ρ (block b M) := rfl

theorem component_mul (b : Bool) (M N : Mat) :
    component q hq ρ b (M * N) = component q hq ρ b M * component q hq ρ b N := by
  simp only [component_apply, block_mul, map_mul]

theorem apply_mul (b : Bool) (M N : Mat) (v : V) :
    component q hq ρ b (M * N) v =
      component q hq ρ b M (component q hq ρ b N v) := by
  rw [component_mul]; rfl

theorem block_idempotent (b : Bool) : IsIdempotentElem (component q hq ρ b 1) := by
  change component q hq ρ b 1 * component q hq ρ b 1 = _
  rw [← component_mul, one_mul]

theorem diagonal_idempotent (b : Bool) :
    IsIdempotentElem (component q hq ρ b (unitMatrix 0 0)) := by
  change component q hq ρ b (unitMatrix 0 0) * component q hq ρ b (unitMatrix 0 0) = _
  rw [← component_mul, unitMatrix_mul]; simp

abbrev BlockSpace (b : Bool) := LinearMap.range (component q hq ρ b 1)
abbrev MultiplicitySpace (b : Bool) := LinearMap.range (component q hq ρ b (unitMatrix 0 0))

theorem block_fixed (b : Bool) (x : BlockSpace q hq ρ b) :
    component q hq ρ b 1 x.val = x.val :=
  IdempotentEndomorphismCornerR2.apply_range _ (block_idempotent q hq ρ b) x

theorem multiplicity_fixed (b : Bool) (w : MultiplicitySpace q hq ρ b) :
    component q hq ρ b (unitMatrix 0 0) w.val = w.val :=
  IdempotentEndomorphismCornerR2.apply_range _ (diagonal_idempotent q hq ρ b) w

theorem multiplicity_block_fixed (b : Bool) (w : MultiplicitySpace q hq ρ b) :
    component q hq ρ b 1 w.val = w.val := by
  obtain ⟨v, hv⟩ := w.property
  rw [← hv, ← apply_mul, one_mul]

theorem upper_kills_multiplicity (b : Bool) (w : MultiplicitySpace q hq ρ b) :
    component q hq ρ b (unitMatrix 0 1) w.val = 0 := by
  obtain ⟨v, hv⟩ := w.property
  rw [← hv, ← apply_mul, unitMatrix_mul]
  simp

def reconstruct (b : Bool) :
    (MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) →ₗ[ℚ] BlockSpace q hq ρ b where
  toFun w := ⟨w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val, by
    refine ⟨w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val, ?_⟩
    rw [map_add, multiplicity_block_fixed, ← apply_mul, one_mul]⟩
  map_add' w z := by
    apply Subtype.ext
    change (w.1.val + z.1.val) + component q hq ρ b (unitMatrix 1 0) (w.2.val + z.2.val) =
      (w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val) +
        (z.1.val + component q hq ρ b (unitMatrix 1 0) z.2.val)
    rw [map_add]
    abel
  map_smul' r w := by apply Subtype.ext; simp [smul_add]

def coordinates (b : Bool) :
    BlockSpace q hq ρ b →ₗ[ℚ] (MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) where
  toFun x := (⟨component q hq ρ b (unitMatrix 0 0) x.val, ⟨x.val, rfl⟩⟩,
    ⟨component q hq ρ b (unitMatrix 0 1) x.val, by
      refine ⟨component q hq ρ b (unitMatrix 0 1) x.val, ?_⟩
      rw [← apply_mul, unitMatrix_mul]; simp⟩)
  map_add' x y := by apply Prod.ext <;> apply Subtype.ext <;> simp
  map_smul' r x := by apply Prod.ext <;> apply Subtype.ext <;> simp

theorem coordinates_reconstruct (b : Bool)
    (w : MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) :
    coordinates q hq ρ b (reconstruct q hq ρ b w) = w := by
  apply Prod.ext <;> apply Subtype.ext
  · change component q hq ρ b (unitMatrix 0 0)
      (w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val) = w.1.val
    rw [map_add, multiplicity_fixed, ← apply_mul, unitMatrix_mul]
    simp
  · change component q hq ρ b (unitMatrix 0 1)
      (w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val) = w.2.val
    rw [map_add, upper_kills_multiplicity, ← apply_mul, unitMatrix_mul]
    simp only [ite_true, zero_add, multiplicity_fixed]

theorem reconstruct_coordinates (b : Bool) (x : BlockSpace q hq ρ b) :
    reconstruct q hq ρ b (coordinates q hq ρ b x) = x := by
  apply Subtype.ext
  change component q hq ρ b (unitMatrix 0 0) x.val +
    component q hq ρ b (unitMatrix 1 0) (component q hq ρ b (unitMatrix 0 1) x.val) = x.val
  rw [← apply_mul, unitMatrix_mul]
  simp only [ite_true]
  rw [← LinearMap.add_apply, ← map_add, diagonal_sum, block_fixed]

def multiplicityEquiv (b : Bool) :
    (MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) ≃ₗ[ℚ] BlockSpace q hq ρ b :=
  { reconstruct q hq ρ b with
    invFun := coordinates q hq ρ b
    left_inv := coordinates_reconstruct q hq ρ b
    right_inv := reconstruct_coordinates q hq ρ b }

theorem reconstruct_action (b : Bool) (M : Mat)
    (w : MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) :
    (reconstruct q hq ρ b
      (M 0 0 • w.1 + M 0 1 • w.2, M 1 0 • w.1 + M 1 1 • w.2)).val =
      component q hq ρ b M (reconstruct q hq ρ b w).val := by
  have h0 := multiplicity_fixed q hq ρ b w.1
  have h1 := multiplicity_fixed q hq ρ b w.2
  change M 0 0 • w.1.val + M 0 1 • w.2.val +
      component q hq ρ b (unitMatrix 1 0) (M 1 0 • w.1.val + M 1 1 • w.2.val) =
    component q hq ρ b M (w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val)
  rw [map_add, map_smul, map_smul, map_add]
  conv_rhs => lhs; rw [← h0, ← apply_mul, mul_unit00]
  rw [← apply_mul, mul_unit10]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h0, h1]
  abel

def multiplicityUnit (b : Bool) (C : (Module.End ℚ V)ˣ)
    (hC : ∀ M : Mat, Commute C.val (component q hq ρ b M)) :
    (Module.End ℚ (MultiplicitySpace q hq ρ b))ˣ :=
  HeckeBlockRangeCorrectionR14.rangeUnit _ C (hC (unitMatrix 0 0))

def blockUnit (b : Bool) (C : (Module.End ℚ V)ˣ)
    (hC : ∀ M : Mat, Commute C.val (component q hq ρ b M)) :
    (Module.End ℚ (BlockSpace q hq ρ b))ˣ :=
  HeckeBlockRangeCorrectionR14.rangeUnit _ C (hC 1)

theorem diagonal_action (b : Bool) (C : (Module.End ℚ V)ˣ)
    (hC : ∀ M : Mat, Commute C.val (component q hq ρ b M))
    (w : MultiplicitySpace q hq ρ b × MultiplicitySpace q hq ρ b) :
    (blockUnit q hq ρ b C hC).val (multiplicityEquiv q hq ρ b w) =
      multiplicityEquiv q hq ρ b
        ((multiplicityUnit q hq ρ b C hC).val w.1,
         (multiplicityUnit q hq ρ b C hC).val w.2) := by
  apply Subtype.ext
  change C.val (w.1.val + component q hq ρ b (unitMatrix 1 0) w.2.val) =
    C.val w.1.val + component q hq ρ b (unitMatrix 1 0) (C.val w.2.val)
  rw [map_add]
  exact congrArg (fun v => C.val w.1.val + v)
    (LinearMap.congr_fun (hC (unitMatrix 1 0)).eq w.2.val)

end Feit.G2PrincipalBlockMultiplicityR27
