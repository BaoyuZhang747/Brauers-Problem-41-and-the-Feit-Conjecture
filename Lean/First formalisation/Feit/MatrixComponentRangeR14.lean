import Feit.RepresentationLiteralRangeCornerR14
import Feit.StandardMatrixProductCornerR2

/-! The selected factor of the original full self-intertwiner algebra is the
full self-intertwiner algebra on its literal central-idempotent range. The
factor inclusion is unital only into its corner; its action on that range is
unital and retains the original value on every vector. -/

noncomputable section
namespace Feit.MatrixComponentRangeR14

open StandardMatrixProductCornerR2 RepresentationLiteralRangeCornerR14

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (ρ : Representation K G V)
  (φ : MatrixProduct (K := K) n ≃ₐ[K] Representation.IntertwiningMap ρ ρ) (i : ι)

/-- The literal original operator supported at the selected factor. -/
def component (M : Matrix (n i) (n i) K) : Representation.IntertwiningMap ρ ρ :=
  φ (Pi.single i M)

theorem component_mul (M N : Matrix (n i) (n i) K) :
    component n ρ φ i (M * N) = component n ρ φ i M * component n ρ φ i N := by
  change φ (Pi.single i (M * N)) = φ (Pi.single i M) * φ (Pi.single i N)
  rw [← map_mul]
  apply congrArg φ
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

theorem component_add (M N : Matrix (n i) (n i) K) :
    component n ρ φ i (M + N) = component n ρ φ i M + component n ρ φ i N := by
  change φ (Pi.single i (M + N)) = φ (Pi.single i M) + φ (Pi.single i N)
  rw [← map_add]
  apply congrArg φ
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

theorem component_smul (a : K) (M : Matrix (n i) (n i) K) :
    component n ρ φ i (a • M) = a • component n ρ φ i M := by
  change φ (Pi.single i (a • M)) = a • φ (Pi.single i M)
  calc
    φ (Pi.single i (a • M)) = φ (a • Pi.single i M) := by
      apply congrArg φ
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h, Ne.symm h]
    _ = a • φ (Pi.single i M) := φ.toLinearEquiv.map_smul a (Pi.single i M)

/-- The selected whole-block identity is an actual idempotent. -/
theorem component_one_idempotent : IsIdempotentElem (component n ρ φ i 1) := by
  change component n ρ φ i 1 * component n ρ φ i 1 = component n ρ φ i 1
  rw [← component_mul, one_mul]

/-- It is central in the original full commutant. -/
theorem component_one_central (f : Representation.IntertwiningMap ρ ρ) :
    Commute (component n ρ φ i 1) f := by
  have h : (Pi.single i (1 : Matrix (n i) (n i) K)) * φ.symm f =
      φ.symm f * Pi.single i 1 := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji, Ne.symm hji]
  exact show component n ρ φ i 1 * f = f * component n ρ φ i 1 from
    by simpa only [map_mul, φ.apply_symm_apply, component] using congrArg φ h

/-- Compression keeps exactly the selected matrix coordinate. -/
theorem component_compress (f : Representation.IntertwiningMap ρ ρ) :
    component n ρ φ i 1 * f * component n ρ φ i 1 =
      component n ρ φ i (φ.symm f i) := by
  apply φ.symm.injective
  simp only [map_mul, component, φ.symm_apply_apply]
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

/-- The actual selected matrix factor is the corner with its own identity. -/
def matrixCorner : Matrix (n i) (n i) K ≃+* (component_one_idempotent n ρ φ i).Corner where
  toFun M := ⟨component n ρ φ i M,
    (Subsemigroup.mem_corner_iff (component_one_idempotent n ρ φ i)).mpr ⟨by
      rw [← component_mul, one_mul], by rw [← component_mul, mul_one]⟩⟩
  invFun z := φ.symm z.val i
  left_inv M := by simp [component]
  right_inv z := by
    apply Subtype.ext
    change component n ρ φ i (φ.symm z.val i) = z.val
    rw [← component_compress]
    have hz := (Subsemigroup.mem_corner_iff (component_one_idempotent n ρ φ i)).mp z.property
    rw [hz.1, hz.2]
  map_mul' M N := Subtype.ext (component_mul n ρ φ i M N)
  map_add' M N := Subtype.ext (component_add n ρ φ i M N)

/-- A derived full algebra equivalence on the same literal selected range. -/
def blockAction : Matrix (n i) (n i) K ≃ₐ[K]
    Representation.IntertwiningMap (component n ρ φ i 1).range.toRepresentation
      (component n ρ φ i 1).range.toRepresentation :=
  { (matrixCorner n ρ φ i).trans
      (cornerEquiv ρ (component n ρ φ i 1) (component_one_idempotent n ρ φ i)).symm with
    commutes' := by
      intro a
      change (cornerEquiv ρ (component n ρ φ i 1)
        (component_one_idempotent n ρ φ i)).symm
          (matrixCorner n ρ φ i (algebraMap K (Matrix (n i) (n i) K) a)) = _
      have hz : matrixCorner n ρ φ i (algebraMap K (Matrix (n i) (n i) K) a) =
          scalarCorner (ρ := ρ) (e := component n ρ φ i 1)
            (he := component_one_idempotent n ρ φ i) a := by
        apply Subtype.ext
        change component n ρ φ i (algebraMap K (Matrix (n i) (n i) K) a) =
          a • component n ρ φ i 1
        rw [Algebra.algebraMap_eq_smul_one]
        exact component_smul n ρ φ i a 1
      rw [hz]
      exact cornerEquiv_symm_scalar ρ (component n ρ φ i 1)
        (component_one_idempotent n ρ φ i) a }

/-- Every local operator is the original component operator on the same vector. -/
theorem blockAction_apply (M : Matrix (n i) (n i) K)
    (x : LinearMap.range (component n ρ φ i 1).toLinearMap) :
    (blockAction n ρ φ i M x : V) = component n ρ φ i M (x : V) :=
  cornerEquiv_symm_apply ρ (component n ρ φ i 1)
    (component_one_idempotent n ρ φ i) (matrixCorner n ρ φ i M) x

end Feit.MatrixComponentRangeR14
