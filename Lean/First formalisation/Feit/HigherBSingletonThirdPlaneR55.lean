import Feit.HigherBSingletonSplitOrthogonalR55
import Feit.B3HyperbolicSpinorR45
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal third-plane reflections in the SAME split quadratic-form group.
Only coordinates e3,f3 move. Their reflecting vector has Q-value a, and
the product of the reflections at 1 and a is the already constructed
third-coordinate GL3 scaling. Grove's precise reflection-norm input may
therefore be applied to these actual matrices; no abstract plane inclusion
or third-plane comparison is supplied. The original spinor map/kernel and
finite orthogonal/character-model identifications remain INTERNAL. -/
noncomputable section
open scoped Classical MatrixGroups BigOperators
set_option Elab.async false
namespace Feit.HigherBSingletonThirdPlaneR55
open Matrix HigherBSingletonDisjointBlocksR55 HigherBSingletonSplitOrthogonalR55
open MatrixGraphFrobeniusR3 OddOrthogonalThirdTorusR34 OddOrthogonalSpinorTorusR34

variable (k : Type) [Field k]

abbrev e3 (r : ℕ) : Index r := ⟨0, 2⟩
abbrev f3 (r : ℕ) : Index r := ⟨1, 2⟩

/-- The actual two-coordinate reflection, with the entire complement fixed. -/
def reflectionLinear (r : ℕ) (a : kˣ) : (Index r → k) →ₗ[k] (Index r → k) where
  toFun v i := if i = e3 r then -((a⁻¹ : kˣ) : k) * v (f3 r)
    else if i = f3 r then -(a : k) * v (e3 r) else v i
  map_add' v w := by
    funext i
    by_cases he : i = e3 r <;> by_cases hf : i = f3 r <;>
      simp [he, hf, mul_add]
  map_smul' c v := by
    funext i
    by_cases he : i = e3 r <;> by_cases hf : i = f3 r <;>
      simp [he, hf, mul_assoc, mul_comm, mul_left_comm]

private theorem reflectionLinear_square (r : ℕ) (a : kˣ) :
    reflectionLinear k r a * reflectionLinear k r a = 1 := by
  ext v i
  by_cases he : i = e3 r
  · subst i
    simp [reflectionLinear, e3, f3, mul_assoc]
  · by_cases hf : i = f3 r
    · subst i
      simp [reflectionLinear, e3, f3, mul_assoc]
    · simp [reflectionLinear, he, hf]

def reflectionGL (r : ℕ) (a : kˣ) : GL (Index r) k where
  val := LinearMap.toMatrix' (reflectionLinear k r a)
  inv := LinearMap.toMatrix' (reflectionLinear k r a)
  val_inv := by rw [← LinearMap.toMatrix'_mul, reflectionLinear_square, LinearMap.toMatrix'_one]
  inv_val := by rw [← LinearMap.toMatrix'_mul, reflectionLinear_square, LinearMap.toMatrix'_one]

theorem reflectionGL_apply (r : ℕ) (a : kˣ) (v : Index r → k) :
    (reflectionGL k r a).val *ᵥ v = reflectionLinear k r a v :=
  LinearMap.toMatrix'_mulVec _ _

theorem reflection_preserves (r : ℕ) (a : kˣ) (v : Index r → k) :
    quadratic k r ((reflectionGL k r a).val *ᵥ v) = quadratic k r v := by
  rw [reflectionGL_apply]
  simp [quadratic, HigherBSingletonShortRootR54.quadratic,
    reflectionLinear, e3, f3, dotProduct, Fin.sum_univ_succ,
    mul_assoc, mul_comm, mul_left_comm]

def reflection (r : ℕ) (a : kˣ) : orthogonal k r :=
  ⟨reflectionGL k r a, reflection_preserves k r a⟩

/-- The literal reflecting vector e3+a*f3, whose norm is a. -/
def reflectionVector (r : ℕ) (a : kˣ) : Index r → k :=
  fun i => if i = e3 r then 1 else if i = f3 r then (a : k) else 0

theorem reflectionVector_norm (r : ℕ) (a : kˣ) :
    quadratic k r (reflectionVector k r a) = (a : k) := by
  simp [quadratic, HigherBSingletonShortRootR54.quadratic,
    reflectionVector, e3, f3, dotProduct, Fin.sum_univ_succ]

private theorem reflectionVector_polar (r : ℕ) (a : kˣ) (v : Index r → k) :
    quadratic k r (v + reflectionVector k r a) - quadratic k r v -
      quadratic k r (reflectionVector k r a) = (a : k) * v (e3 r) + v (f3 r) := by
  simp [quadratic, HigherBSingletonShortRootR54.quadratic,
    reflectionVector, e3, f3, dotProduct, Fin.sum_univ_succ]
  ring

/-- The defining reflection formula for the exact split form; no plane-model
identification is assumed. This is the point at which Grove's norm input applies. -/
theorem reflection_formula (r : ℕ) (a : kˣ) (v : Index r → k) :
    (reflection k r a).val.val *ᵥ v = v -
      ((quadratic k r (v + reflectionVector k r a) - quadratic k r v -
        quadratic k r (reflectionVector k r a)) /
        quadratic k r (reflectionVector k r a)) • reflectionVector k r a := by
  change (reflectionGL k r a).val *ᵥ v = _
  rw [reflectionGL_apply, reflectionVector_polar, reflectionVector_norm]
  funext i
  by_cases he : i = e3 r
  · subst i
    change -((a⁻¹ : kˣ) : k) * v (f3 r) =
      v (e3 r) - (((a : k) * v (e3 r) + v (f3 r)) / (a : k)) * 1
    simp only [Units.val_inv_eq_inv_val]
    field_simp <;> ring
  · by_cases hf : i = f3 r
    · subst i
      change -(a : k) * v (e3 r) =
        v (f3 r) - (((a : k) * v (e3 r) + v (f3 r)) / (a : k)) * (a : k)
      field_simp <;> ring
    · simp [reflectionLinear, reflectionVector, he, hf]

private def linearBlocks (r : ℕ) (g : GL (Fin 3) k) :
    ∀ b : Fin 5, GL (Fin (blockSize r b)) k :=
  Fin.cases g (Fin.cases (inverseTranspose g)
    (Fin.cases (SpecialLinearGroup.toGL (1 : SL(3, k)))
      (Fin.cases 1 (Fin.cases 1 (fun i => Fin.elim0 i)))))

private theorem linear_block_apply (r : ℕ) (g : GL (Fin 3) k)
    (v : Index r → k) (b : Fin 5) (i : Fin (blockSize r b)) :
    ((matrixEmbedding k r (g, 1)).val *ᵥ v) ⟨b, i⟩ =
      ((linearBlocks k r g b).val *ᵥ (fun j => v ⟨b, j⟩)) i := by
  change (Matrix.blockDiagonal' (fun b => (linearBlocks k r g b).val) *ᵥ v) ⟨b, i⟩ = _
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · simp
  · intro c hc
    exact Finset.sum_eq_zero fun _ _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc.symm, zero_mul]

/-- The actual GL3 block lands in the full orthogonal group via the already
proved determinant-one embedding. -/
def block (r : ℕ) : GL (Fin 3) k →* orthogonal k r where
  toFun g := ⟨matrixEmbedding k r (g, 1), matrixEmbedding_preserves k r (g, 1)⟩
  map_one' := by apply Subtype.ext; exact map_one (matrixEmbedding k r)
  map_mul' g h := by
    apply Subtype.ext
    change matrixEmbedding k r (g * h, 1) =
      matrixEmbedding k r (g, 1) * matrixEmbedding k r (h, 1)
    simpa only [Prod.mk_mul_mk, one_mul] using
      map_mul (matrixEmbedding k r) (g, 1) (h, 1)

section Finite
variable [Finite k]

/-- The product is exactly the existing third-coordinate scaling on the same
ambient coordinates, including the identity complement. -/
theorem reflection_product_third (r : ℕ) (a : kˣ) :
    reflection k r 1 * reflection k r a = block k r (third a) := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  change ((reflectionGL k r 1).val * (reflectionGL k r a).val) *ᵥ v =
    (matrixEmbedding k r (third a, 1)).val *ᵥ v
  rw [← Matrix.mulVec_mulVec]
  rw [reflectionGL_apply, reflectionGL_apply]
  funext x
  rcases x with ⟨b, i⟩
  rw [linear_block_apply]
  fin_cases b
  · change reflectionLinear k r 1 (reflectionLinear k r a v) ⟨0, i⟩ =
      ((third a).val *ᵥ (fun j : Fin 3 => v ⟨0, j⟩)) i
    fin_cases i <;>
      simp [reflectionLinear, e3, f3, third, Matrix.mulVec_diagonal, Fin.ext_iff, blockSize] <;> rfl
  · change reflectionLinear k r 1 (reflectionLinear k r a v) ⟨1, i⟩ =
      ((third a).inv.transpose *ᵥ (fun j : Fin 3 => v ⟨1, j⟩)) i
    fin_cases i <;>
      simp [reflectionLinear, e3, f3, third, Matrix.mulVec_diagonal, Fin.ext_iff, blockSize] <;> rfl
  · change reflectionLinear k r 1 (reflectionLinear k r a v) ⟨2, i⟩ =
      ((1 : Matrix (Fin 3) (Fin 3) k) *ᵥ (fun j => v ⟨2, j⟩)) i
    simp [reflectionLinear, e3, f3, Fin.ext_iff]
  · change reflectionLinear k r 1 (reflectionLinear k r a v) ⟨3, i⟩ =
      ((1 : Matrix (Fin r) (Fin r) k) *ᵥ (fun j => v ⟨3, j⟩)) i
    simp [reflectionLinear, e3, f3, Fin.ext_iff]
  · change reflectionLinear k r 1 (reflectionLinear k r a v) ⟨4, i⟩ =
      ((1 : Matrix (Fin r) (Fin r) k) *ᵥ (fun j => v ⟨4, j⟩)) i
    simp [reflectionLinear, e3, f3, Fin.ext_iff]

variable (theta : orthogonal k r →* SquareClasses k)
    (hreflectionNorm : ∀ a, theta (reflection k r a) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)

include hreflectionNorm in
theorem third_spinor (a : kˣ) : theta (block k r (third a)) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a := by
  rw [← reflection_product_third, map_mul, hreflectionNorm, hreflectionNorm,
    map_one, one_mul]

include hreflectionNorm in
/-- The determinant formula on the concrete GL3 block, using only the precise
reflection norm and the already established SL3 perfectness input. -/
theorem block_spinor (hSL3 : Group.IsPerfect (SL(3, k))) (g : GL (Fin 3) k) :
    theta (block k r g) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g) := by
  let t := third (GeneralLinearGroup.det g)
  let c := g * t⁻¹
  have hdet : GeneralLinearGroup.det c = 1 := by
    dsimp only [c, t]
    rw [map_mul, map_inv, third_det, mul_inv_cancel]
  let q : SL(3, k) := ⟨c.val, congrArg Units.val hdet⟩
  have hq : SpecialLinearGroup.toGL q = c := by apply Units.ext; rfl
  have hc := B3HyperbolicSpinorR45.special_spinor_one theta (block k r) hSL3 q
  rw [hq] at hc
  change theta (block k r (g * t⁻¹)) = 1 at hc
  rw [map_mul, map_inv, map_mul, map_inv] at hc
  have he : theta (block k r g) = theta (block k r t) := mul_inv_eq_one.mp hc
  exact he.trans (third_spinor k theta hreflectionNorm (GeneralLinearGroup.det g))

end Finite
end Feit.HigherBSingletonThirdPlaneR55
