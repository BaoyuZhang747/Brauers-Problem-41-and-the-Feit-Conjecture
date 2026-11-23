import Feit.DependentBlockDiagonalDetR6
import Feit.QuadraticHermitianBlockAssemblyR3
import Feit.StandardUnitaryDeterminantQuotientR3

/-! Literal block aggregation of identity-Gram unitary groups. Preservation
of the form follows from the existing block Gram multiplication identity;
the dimension change is an actual index reindexing. No form classification
or cycle-factor existence premise is introduced. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StandardUnitaryBlockEmbeddingR6
open CenteredStandardUnitaryGroupR3 QuadraticFiniteFieldTraceOneR2
open FiniteUnitaryFixedMatricesR3 HermitianIsometryGroupEquivR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {B : Type*} [Fintype B] [DecidableEq B] (d : B → ℕ)

def rawHom : (∀ b, standardGU F K hquad (d b)) →*
    Matrix.GeneralLinearGroup (Σ b, Fin (d b)) K :=
  (DependentBlockDiagonalDetR6.blockHom (fun b => Fin (d b)) K).comp
    { toFun := fun g b => (g b).val
      map_one' := rfl
      map_mul' _ _ := rfl }

theorem rawHom_val (g : ∀ b, standardGU F K hquad (d b)) :
    (rawHom F K hquad d g).val = Matrix.blockDiagonal' (fun b => (g b).val.val) := rfl

theorem rawHom_mem (g : ∀ b, standardGU F K hquad (d b)) :
    rawHom F K hquad d g ∈
      unitaryGroup (sigma F K hquad).toRingEquiv (1 : (Matrix (Σ b, Fin (d b)) _ K)ˣ) := by
  rw [mem_unitaryGroup]
  change ((Matrix.blockDiagonal' (fun b => (g b).val.val)).map (sigma F K hquad)).transpose *
    1 * Matrix.blockDiagonal' (fun b => (g b).val.val) = 1
  have hb := QuadraticHermitianBlockAssemblyR3.blockDiagonalUnit_gram F K hquad
    (fun b => Fin (d b)) (fun b => (g b).val) (fun _ => 1)
  have hOne : Matrix.blockDiagonal' (fun b => (1 : Matrix (Fin (d b)) (Fin (d b)) K)) = 1 :=
    Matrix.blockDiagonal'_one
  rw [hOne] at hb
  change ((Matrix.blockDiagonal' (fun b => (g b).val.val)).map (sigma F K hquad)).transpose *
    1 * Matrix.blockDiagonal' (fun b => (g b).val.val) = _ at hb
  refine hb.trans ?_
  have hg : (fun b => ((g b).val.val.map (sigma F K hquad)).transpose * 1 * (g b).val.val) =
      (fun b => (1 : Matrix (Fin (d b)) (Fin (d b)) K)) := by
    funext b
    simpa only [mul_one] using (mem_standardGU F K hquad (d b) (g b).val).mp (g b).property
  rw [hg, hOne]

def blockHom : (∀ b, standardGU F K hquad (d b)) →*
    unitaryGroup (sigma F K hquad).toRingEquiv (1 : (Matrix (Σ b, Fin (d b)) _ K)ˣ) :=
  (rawHom F K hquad d).codRestrict _ (rawHom_mem F K hquad d)

theorem blockHom_injective : Function.Injective (blockHom F K hquad d) := by
  intro g h he
  have hv := congrArg Subtype.val he
  have hs := DependentBlockDiagonalDetR6.blockHom_injective (fun b => Fin (d b)) K hv
  funext b
  exact Subtype.ext (congrFun hs b)

variable (n : ℕ) (hsize : ∑ b, d b = n)

def indexEquiv : (Σ b, Fin (d b)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hsize)

def embedding : (∀ b, standardGU F K hquad (d b)) →* standardGU F K hquad n :=
  (standardReindexEquiv (indexEquiv d n hsize) (sigma F K hquad).toRingEquiv).toMonoidHom.comp
    (blockHom F K hquad d)

theorem embedding_val (g : ∀ b, standardGU F K hquad (d b)) :
    (embedding F K hquad d n hsize g).val =
      unitReindex (indexEquiv d n hsize) (rawHom F K hquad d g) := rfl

theorem embedding_injective : Function.Injective (embedding F K hquad d n hsize) :=
  (standardReindexEquiv (indexEquiv d n hsize) (sigma F K hquad).toRingEquiv).injective.comp
    (blockHom_injective F K hquad d)

theorem embedding_det (g : ∀ b, standardGU F K hquad (d b)) :
    StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad n
      (embedding F K hquad d n hsize g) =
        ∏ b, StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (d b) (g b) := by
  apply Subtype.ext
  apply Units.ext
  change (Matrix.reindex (indexEquiv d n hsize) (indexEquiv d n hsize)
    (Matrix.blockDiagonal' (fun b => (g b).val.val))).det = _
  rw [Matrix.det_reindex_self, DependentBlockDiagonalDetR6.det_blockDiagonal]
  change (∏ b, (g b).val.val.det) =
    ↑((CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad).subtype
      (∏ b, StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (d b) (g b)))
  rw [map_prod, Units.coe_prod]
  rfl

end Feit.StandardUnitaryBlockEmbeddingR6
