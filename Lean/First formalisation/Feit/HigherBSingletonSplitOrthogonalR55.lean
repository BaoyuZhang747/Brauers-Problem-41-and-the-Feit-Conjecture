import Feit.HigherBSingletonDisjointBlocksR55

/-! The literal split-form ambient group for the original singleton matrices.
Its elements preserve exactly sum x_i*y_i+c^2 on the already chosen rank9+2r
coordinates. The determinant-one subgroup and coefficient action are actual
subgroups/maps, and the original block embedding lands in them by the passed
matrix calculation. This is not the identity-form orthogonal group. The
identification of Omega with the spinor kernel, the Grove reflection norm,
and the original character/model population remain separate INTERNAL data. -/
noncomputable section
open scoped Classical MatrixGroups BigOperators
set_option Elab.async false
namespace Feit.HigherBSingletonSplitOrthogonalR55
open Matrix HigherBSingletonDisjointBlocksR55 MatrixGraphFrobeniusR3

variable (k : Type) [Field k]

/-- The actual matrix stabilizer of the prescribed split quadratic form. -/
def orthogonal (r : ℕ) : Subgroup (GL (Index r) k) where
  carrier := {g | ∀ v, quadratic k r (g.val *ᵥ v) = quadratic k r v}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro g h hg hh v
    change quadratic k r ((g.val * h.val) *ᵥ v) = quadratic k r v
    rw [← Matrix.mulVec_mulVec, hg, hh]
  inv_mem' := by
    intro g hg v
    have he := hg (g.inv *ᵥ v)
    rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec] at he
    exact he.symm

/-- Determinant one inside the same split-form stabilizer. -/
def specialOrthogonal (r : ℕ) : Subgroup (GL (Index r) k) :=
  orthogonal k r ⊓ (GeneralLinearGroup.det : GL (Index r) k →* kˣ).ker

/-- Membership is derived from the original block matrix, not supplied. -/
def embedding (r : ℕ) : Factors k →* specialOrthogonal k r where
  toFun z := ⟨matrixEmbedding k r z,
    matrixEmbedding_preserves k r z, matrixEmbedding_det k r z⟩
  map_one' := by apply Subtype.ext; exact map_one (matrixEmbedding k r)
  map_mul' z w := by apply Subtype.ext; exact map_mul (matrixEmbedding k r) z w

theorem embedding_injective (r : ℕ) : Function.Injective (embedding k r) := by
  intro z w he
  exact matrixEmbedding_injective k r (congrArg Subtype.val he)

/-- Coefficient naturality of the SAME split form, including its identity tail. -/
theorem quadratic_coefficients (r : ℕ) (sigma : k ≃+* k) (v : Index r → k) :
    quadratic k r (fun i => sigma (v i)) = sigma (quadratic k r v) := by
  simp [HigherBSingletonDisjointBlocksR55.quadratic,
    HigherBSingletonShortRootR54.quadratic, dotProduct, map_sum, map_add, map_mul, map_pow]

theorem coefficients_mem_orthogonal (r : ℕ) (sigma : k ≃+* k)
    (g : GL (Index r) k) (hg : g ∈ orthogonal k r) :
    coefficients sigma g ∈ orthogonal k r := by
  intro v
  have hm : (coefficients sigma g).val *ᵥ v =
      (fun i => sigma ((g.val *ᵥ (fun j => sigma.symm (v j))) i)) := by
    funext i
    simp [coefficients_val, Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [hm, quadratic_coefficients, hg, quadratic_coefficients, sigma.apply_symm_apply]

private theorem coefficients_mem_special (r : ℕ) (sigma : k ≃+* k)
    (g : specialOrthogonal k r) : coefficients sigma g.val ∈ specialOrthogonal k r := by
  refine ⟨coefficients_mem_orthogonal k r sigma g.val g.property.1, ?_⟩
  change GeneralLinearGroup.det (coefficients sigma g.val) = 1
  have hd : GeneralLinearGroup.det g.val = 1 := g.property.2
  rw [StandardMatrixFixedDeterminantR6.coefficients_det, hd, map_one]

/-- The actual field automorphism on the determinant-one split-form group. -/
def fieldAction (r : ℕ) (sigma : k ≃+* k) : MulAut (specialOrthogonal k r) where
  toFun g := ⟨coefficients sigma g.val, coefficients_mem_special k r sigma g⟩
  invFun g := ⟨coefficients sigma.symm g.val, coefficients_mem_special k r sigma.symm g⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [coefficients_val]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [coefficients_val]
  map_mul' g h := by apply Subtype.ext; exact map_mul (coefficients sigma) g.val h.val

theorem fieldAction_embedding (r : ℕ) (sigma : k ≃+* k) (z : Factors k) :
    fieldAction k r sigma (embedding k r z) =
      embedding k r (coefficients sigma z.1, shortRangeMap k sigma z.2) := by
  apply Subtype.ext
  exact matrixEmbedding_map k r sigma z

end Feit.HigherBSingletonSplitOrthogonalR55
