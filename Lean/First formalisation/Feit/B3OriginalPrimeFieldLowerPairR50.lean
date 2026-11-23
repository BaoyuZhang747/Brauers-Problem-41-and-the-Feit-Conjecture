import Feit.MatrixNormCarrier
import Mathlib.FieldTheory.Finite.Basic

/-! The literal commuting d=diag(i,i,-1), v=I+E12 in the manuscript's
SL3 prime-field Levi. Only the original injective Levi inclusion and its
prime-field fixation are left as structural inputs; this file derives the
displayed product subgroup and its orders. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalPrimeFieldLowerPairR50
open Matrix
variable {F : Type*} [Field F]

def pairMatrix (x : Fˣ × Multiplicative F) : Matrix (Fin 3) (Fin 3) F :=
  !![x.1, (x.1 : F) * x.2.toAdd, 0;
      0, x.1, 0;
      0, 0, ((x.1⁻¹ : Fˣ) : F)^2]

theorem pairMatrix_det (x : Fˣ × Multiplicative F) : det (pairMatrix x) = 1 := by
  have h : (x.1 : F) * (x.1 : F) * (((x.1⁻¹ : Fˣ) : F)^2) = 1 := by
    calc
      _ = ((x.1 : F) * ((x.1⁻¹ : Fˣ) : F))^2 := by ring
      _ = 1 := by simp
  simpa [pairMatrix, Matrix.det_fin_three, mul_assoc] using h

def pair : Fˣ × Multiplicative F →* SpecialLinearGroup (Fin 3) F where
  toFun x := ⟨pairMatrix x, pairMatrix_det x⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairMatrix]
  map_mul' x y := by
    apply Subtype.ext
    change pairMatrix (x * y) = pairMatrix x * pairMatrix y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairMatrix, Matrix.mul_apply, Fin.sum_univ_three, mul_add, add_mul,
        mul_pow, mul_comm, mul_left_comm, mul_assoc, add_comm]

theorem pair_injective : Function.Injective (pair (F := F)) := by
  intro x y h
  have ha : x.1 = y.1 := by
    apply Units.ext
    exact congrArg (fun A : SpecialLinearGroup (Fin 3) F => A 0 0) h
  apply Prod.ext ha
  change x.2.toAdd = y.2.toAdd
  have ht := congrArg (fun A : SpecialLinearGroup (Fin 3) F => A 0 1) h
  change (x.1 : F) * x.2.toAdd = (y.1 : F) * y.2.toAdd at ht
  rw [ha] at ht
  exact mul_left_cancel₀ y.1.ne_zero ht

def diagonal (i : Fˣ) : SpecialLinearGroup (Fin 3) F := pair (i, 1)
def unipotent : SpecialLinearGroup (Fin 3) F := pair (1, Multiplicative.ofAdd (1 : F))

theorem diagonal_matrix (i : Fˣ) (hi : (i : F)^2 = -1) :
    (diagonal i : Matrix (Fin 3) (Fin 3) F) = !![(i : F),0,0;0,(i : F),0;0,0,-1] := by
  have hinv : (((i⁻¹ : Fˣ) : F)^2) = -1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hi]
    simp
  change pairMatrix (i, 1) = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [diagonal, pair, pairMatrix, hinv, hi]

theorem unipotent_matrix :
    (unipotent (F := F) : Matrix (Fin 3) (Fin 3) F) = !![1,1,0;0,1,0;0,0,1] := by
  change pairMatrix (1, Multiplicative.ofAdd (1 : F)) = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [unipotent, pair, pairMatrix]

theorem diagonal_order (i : Fˣ) : orderOf (diagonal i) = orderOf i := by
  let h := (pair (F := F)).comp (MonoidHom.inl Fˣ (Multiplicative F))
  exact orderOf_injective h (by
    intro x y he
    exact congrArg Prod.fst (pair_injective he)) i

theorem diagonal_order_four (i : Fˣ) (hi : (i : F)^2 = -1)
    (hodd : (2 : F) ≠ 0) : orderOf (diagonal i) = 4 := by
  rw [diagonal_order]
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have he : (i : F)^2 = 1 := by
      simpa using congrArg (fun u : Fˣ => (u : F)) h
    have hn : (-1 : F) = 1 := hi.symm.trans he
    apply hodd
    calc
      (2 : F) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hn]
      _ = 0 := by ring
  · apply Units.ext
    change (i : F)^4 = 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, hi]
    simp

theorem unipotent_order (p : ℕ) [CharP F p] : orderOf (unipotent (F := F)) = p := by
  let h := (pair (F := F)).comp (MonoidHom.inr Fˣ (Multiplicative F))
  exact (orderOf_injective h (by
    intro x y he
    exact congrArg Prod.snd (pair_injective he)) (Multiplicative.ofAdd (1 : F))).trans
      (CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p))

def factors (i : Fˣ) : Subgroup.zpowers i ×
    Subgroup.zpowers (Multiplicative.ofAdd (1 : F)) →* SpecialLinearGroup (Fin 3) F :=
  pair.comp ((Subgroup.zpowers i).subtype.prodMap
    (Subgroup.zpowers (Multiplicative.ofAdd (1 : F))).subtype)

theorem factors_injective (i : Fˣ) : Function.Injective (factors i) := by
  intro x y h
  have he := pair_injective h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Subtype.ext (congrArg Prod.snd he))

variable {G : Type*} [Group G]

def originalFactors (i : Fˣ) (levi : SpecialLinearGroup (Fin 3) F →* G) :=
  levi.comp (factors i)

theorem originalFactors_injective (i : Fˣ) (levi : SpecialLinearGroup (Fin 3) F →* G)
    (hinj : Function.Injective levi) : Function.Injective (originalFactors i levi) :=
  hinj.comp (factors_injective i)

theorem originalFactors_fixed (i : Fˣ) (levi : SpecialLinearGroup (Fin 3) F →* G)
    (phi : MulAut G) (hfixed : ∀ A, phi (levi A) = levi A)
    (x : Subgroup.zpowers i × Subgroup.zpowers (Multiplicative.ofAdd (1 : F))) :
    phi (originalFactors i levi x) = originalFactors i levi x :=
  hfixed (factors i x)

end Feit.B3OriginalPrimeFieldLowerPairR50
