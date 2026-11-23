import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Norm.Basic

/-! The actual determinant-corrected torus and commuting unipotent block
used in e7_carriers.tex. A two-dimensional torus block gives eight matrix
coordinates. The final three coordinates are fixed, forcing every scalar
matrix in the constructed product to be the identity. -/

noncomputable section
namespace Feit.MatrixNormCarrier
open Matrix

variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def block : SpecialLinearGroup ι F × SpecialLinearGroup κ F →*
    SpecialLinearGroup (ι ⊕ κ) F where
  toFun x := ⟨fromBlocks x.1 0 0 x.2, by
    rw [det_fromBlocks_zero₂₁, x.1.property, x.2.property, one_mul]⟩
  map_one' := Subtype.ext (fromBlocks_one)
  map_mul' x y := Subtype.ext (by
    change fromBlocks ((x.1 : Matrix ι ι F) * (y.1 : Matrix ι ι F)) 0 0
        ((x.2 : Matrix κ κ F) * (y.2 : Matrix κ κ F)) =
      fromBlocks (x.1 : Matrix ι ι F) 0 0 (x.2 : Matrix κ κ F) * fromBlocks y.1 0 0 y.2
    simp only [fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add])

theorem block_injective : Function.Injective (block (F := F) (ι := ι) (κ := κ)) := by
  intro x y h
  have he := congrArg (fun A : SpecialLinearGroup (ι ⊕ κ) F => (A : Matrix (ι ⊕ κ) (ι ⊕ κ) F)) h
  change fromBlocks (x.1 : Matrix ι ι F) 0 0 (x.2 : Matrix κ κ F) =
    fromBlocks (y.1 : Matrix ι ι F) 0 0 (y.2 : Matrix κ κ F) at he
  apply Prod.ext
  · apply Subtype.ext
    simpa only [toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ he
  · apply Subtype.ext
    simpa only [toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ he

def corrected (A : Matrix.GeneralLinearGroup ι F) : SpecialLinearGroup (ι ⊕ Fin 1) F :=
  ⟨fromBlocks A 0 0 (diagonal (fun _ : Fin 1 => ((Matrix.GeneralLinearGroup.det A)⁻¹ : Fˣ))), by
    simp [det_fromBlocks_zero₂₁, ← Matrix.GeneralLinearGroup.val_det_apply]⟩

def correctedHom : Matrix.GeneralLinearGroup ι F →* SpecialLinearGroup (ι ⊕ Fin 1) F where
  toFun := corrected
  map_one' := Subtype.ext (by simp [corrected, ← diagonal_one])
  map_mul' A B := Subtype.ext (by
    change (corrected (A * B) : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) F) =
      (corrected A : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) F) * corrected B
    simp [corrected, fromBlocks_multiply, ← diagonal_mul_diagonal, mul_comm])

theorem corrected_injective : Function.Injective (correctedHom (F := F) (ι := ι)) := by
  intro A B h
  apply Units.ext
  change corrected A = corrected B at h
  have he := congrArg (fun x : SpecialLinearGroup (ι ⊕ Fin 1) F =>
    Matrix.toBlocks₁₁ (x : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) F)) h
  change Matrix.toBlocks₁₁ (fromBlocks (A : Matrix ι ι F) 0 0 _) =
    Matrix.toBlocks₁₁ (fromBlocks (B : Matrix ι ι F) 0 0 _) at he
  simpa only [toBlocks_fromBlocks₁₁] using he

def unipotent (t : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, t; 0, 1], by simp [det_fin_two]⟩

def unipotentHom : Multiplicative F →* SpecialLinearGroup (Fin 2) F where
  toFun t := unipotent t.toAdd
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [unipotent]
  map_mul' s t := by
    apply Subtype.ext
    change (!![1, s.toAdd + t.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) F) =
      !![1, s.toAdd; 0, 1] * !![1, t.toAdd; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem unipotent_injective : Function.Injective (unipotentHom (F := F)) := by
  intro s t h
  have he := congrArg (fun A : SpecialLinearGroup (Fin 2) F => A 0 1) h
  exact congrArg Multiplicative.ofAdd he

abbrev Index (ι : Type*) := (ι ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 3)

/-- The literal block product, not merely an abstract product embedding. -/
def carrier : Matrix.GeneralLinearGroup ι F × Multiplicative F →*
    SpecialLinearGroup (Index ι) F :=
  block.comp (correctedHom.prodMap
    (block.comp ((MonoidHom.inl (SpecialLinearGroup (Fin 2) F)
      (SpecialLinearGroup (Fin 3) F)).comp unipotentHom)))

theorem carrier_injective : Function.Injective (carrier (F := F) (ι := ι)) := by
  intro x y h
  have hxy := block_injective h
  apply Prod.ext
  · exact corrected_injective (congrArg Prod.fst hxy)
  · exact unipotent_injective (congrArg Prod.fst (block_injective (congrArg Prod.snd hxy)))

def torus : Matrix.GeneralLinearGroup ι F →* SpecialLinearGroup (Index ι) F :=
  carrier.comp (MonoidHom.inl _ _)

def additive : Multiplicative F →* SpecialLinearGroup (Index ι) F :=
  carrier.comp (MonoidHom.inr _ _)

theorem commute (A : Matrix.GeneralLinearGroup ι F) (t : Multiplicative F) :
    Commute (torus A) (additive (ι := ι) t) := by
  exact (show Commute (A, (1 : Multiplicative F)) (1, t) by
    apply Prod.ext <;> simp).map carrier

theorem carrier_scalar (x : Matrix.GeneralLinearGroup ι F × Multiplicative F) (c : F)
    (h : (carrier x : Matrix (Index ι) (Index ι) F) = c • 1) :
    c = 1 ∧ x = 1 := by
  have hc := congrFun (congrFun h (Sum.inr (Sum.inr (0 : Fin 3))))
    (Sum.inr (Sum.inr (0 : Fin 3)))
  change (1 : F) = c * 1 at hc
  have hc' : c = 1 := by simpa only [mul_one] using hc.symm
  refine ⟨hc', carrier_injective ?_⟩
  apply Subtype.ext
  simpa [hc'] using h

theorem torus_order (A : Matrix.GeneralLinearGroup ι F) : orderOf (torus A) = orderOf A :=
  orderOf_injective (torus (F := F) (ι := ι)) (by
    intro A B h
    exact congrArg Prod.fst (carrier_injective h)) A

theorem additive_order (t : Multiplicative F) :
    orderOf (additive (ι := ι) t) = orderOf t :=
  orderOf_injective (additive (F := F) (ι := ι)) (by
    intro s t h
    exact congrArg Prod.snd (carrier_injective h)) t

end Feit.MatrixNormCarrier
