import Feit.FieldPrimeCyclicTwelveMatricesR32
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! Literal matrices used in the triality-unipotent argument.  The only
group-theoretic transport is the prescribed injective subsystem map; its
Frobenius compatibility is retained explicitly. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentMatricesR33
open Matrix FieldPrimeCyclicTwelveMatricesR32
open scoped MatrixGroups

variable {k : Type*} [Field k]

/-- The manuscript's diag(R,1), with R=[0,-1;1,0]. -/
def oddMatrix : SL(3, k) :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem oddMatrix_eq_inv :
    (oddMatrix : SL(3, k)) = (blockQuarter : SL(3, k))⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  apply Subtype.ext
  change (!![0, -1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) *
    !![0, 1, 0; -1, 0, 0; 0, 0, 1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three]

theorem oddMatrix_order (hodd : (2 : k) ≠ 0) :
    orderOf (oddMatrix : SL(3, k)) = 4 := by
  rw [oddMatrix_eq_inv, orderOf_inv]
  exact blockQuarter_order hodd

theorem oddMatrix_fixed (sigma : k ≃+* k) :
    SpecialLinearGroup.map sigma.toRingHom (oddMatrix : SL(3, k)) = oddMatrix := by
  apply Subtype.ext
  change (!![0, -1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k).map sigma =
    !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- I+cE13, the same J0-squared parameter as in the manuscript. -/
def additiveMatrix (c : k) : SL(3, k) :=
  ⟨!![1, 0, c; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def additiveHom : Multiplicative k →* SL(3, k) where
  toFun c := additiveMatrix c.toAdd
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [additiveMatrix]
  map_mul' c d := by
    apply Subtype.ext
    change (!![1, 0, c.toAdd + d.toAdd; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, c.toAdd; 0, 1, 0; 0, 0, 1] * !![1, 0, d.toAdd; 0, 1, 0; 0, 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three, add_comm]

theorem additiveHom_injective : Function.Injective (additiveHom : Multiplicative k →* SL(3, k)) := by
  intro c d h
  have he := congrArg (fun g : SL(3, k) => g 0 2) h
  exact Multiplicative.toAdd.injective he

theorem additiveMatrix_commutes (c : k) :
    Commute (additiveMatrix c) (charTwoUnipotent (0 : k)) := by
  change (additiveMatrix c) * charTwoUnipotent 0 =
      charTwoUnipotent 0 * additiveMatrix c
  apply Subtype.ext
  change (!![1, 0, c; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) *
    !![1, 1, 0; 0, 1, 1; 0, 0, 1] =
    !![1, 1, 0; 0, 1, 1; 0, 0, 1] * !![1, 0, c; 0, 1, 0; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three]

theorem additiveMatrix_one [CharP k 2] :
    additiveMatrix (1 : k) = charTwoUnipotent (0 : k) ^ 2 := by
  apply Subtype.ext
  exact (charTwo_square (0 : k)).symm

theorem evenMatrix_fixed (sigma : k ≃+* k) :
    SpecialLinearGroup.map sigma.toRingHom (charTwoUnipotent (0 : k)) =
      charTwoUnipotent 0 := by
  apply Subtype.ext
  change (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k).map sigma =
    !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem additiveMatrix_map (sigma : k ≃+* k) (c : k) :
    SpecialLinearGroup.map sigma.toRingHom (additiveMatrix c) = additiveMatrix (sigma c) := by
  apply Subtype.ext
  change (!![1, 0, c; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k).map sigma =
    !![1, 0, sigma c; 0, 1, 0; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def additiveAut (sigma : k ≃+* k) : MulAut (Multiplicative k) :=
  AddEquiv.toMultiplicative sigma.toAddEquiv

variable {S : Type*} [Group S]

/-- The original finite fixed-point embedding transports the literal odd matrix. -/
theorem original_odd (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S) (sigma : k ≃+* k)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map sigma.toRingHom M))
    (hodd : (2 : k) ≠ 0) :
    orderOf (iota oddMatrix) = 4 ∧ phi (iota oddMatrix) = iota oddMatrix := by
  constructor
  · exact (orderOf_injective iota hiota _).trans (oddMatrix_order hodd)
  · rw [he, oddMatrix_fixed]

/-- The original even matrix and additive parameter retain the same iota and phi. -/
theorem original_even [CharP k 2]
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S) (sigma : k ≃+* k)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map sigma.toRingHom M)) :
    orderOf (iota (charTwoUnipotent (0 : k))) = 4 ∧
    phi (iota (charTwoUnipotent (0 : k))) = iota (charTwoUnipotent 0) ∧
    (∀ c, Commute ((iota.comp additiveHom) c) (iota (charTwoUnipotent (0 : k)))) ∧
    (∀ c, (iota.comp additiveHom) (additiveAut sigma c) = phi ((iota.comp additiveHom) c)) ∧
    (iota.comp additiveHom) (Multiplicative.ofAdd (1 : k)) =
      iota (charTwoUnipotent (0 : k)) ^ 2 := by
  refine ⟨(orderOf_injective iota hiota _).trans (charTwo_order 0), ?_, ?_, ?_, ?_⟩
  · rw [he, evenMatrix_fixed]
  · intro c
    exact (additiveMatrix_commutes c.toAdd).map iota
  · intro c
    change iota (additiveMatrix (sigma c.toAdd)) = phi (iota (additiveMatrix c.toAdd))
    rw [he, additiveMatrix_map]
  · change iota (additiveMatrix 1) = iota (charTwoUnipotent 0) ^ 2
    rw [additiveMatrix_one, map_pow]

end Feit.TrialityUnipotentMatricesR33
