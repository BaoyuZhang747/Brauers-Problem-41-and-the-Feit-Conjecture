import Feit.CenteredUnitaryCorrectedGroupsR3
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Concrete group transport along an actual Gram isometry and along actual
matrix-coordinate equivalences. These are algebraic transport lemmas; the
source signed-form isometry is constructed separately. -/

noncomputable section
namespace Feit.HermitianIsometryGroupEquivR3
open FiniteUnitaryFixedMatricesR3 CenteredUnitaryCorrectedGroupsR3

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]

theorem conjugation_mem_iff (σ : K ≃+* K) (H H' T : (Matrix I I K)ˣ)
    (hT : (T.val.map σ).transpose * H.val * T.val = H'.val) (u : (Matrix I I K)ˣ) :
    MulAut.conj T u ∈ unitaryGroup σ H ↔ u ∈ unitaryGroup σ H' := by
  have he : transposeUnit σ T * H * T = H' := Units.ext hT
  rw [mem_unitaryGroup, mem_unitaryGroup]
  change ((transposeUnit σ (T * u * T⁻¹) * H * (T * u * T⁻¹)).val = H.val) ↔
    ((transposeUnit σ u * H' * u).val = H'.val)
  rw [← Units.ext_iff, ← Units.ext_iff, conjugate_gram_iff, he]

/-- From the target Gram form to the original form, by literal T u T^-1. -/
def groupEquiv (σ : K ≃+* K) (H H' T : (Matrix I I K)ˣ)
    (hT : (T.val.map σ).transpose * H.val * T.val = H'.val) :
    unitaryGroup σ H' ≃* unitaryGroup σ H :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (MulAut.conj T)
    (conjugation_mem_iff σ H H' T hT)

@[simp] theorem groupEquiv_val (σ : K ≃+* K) (H H' T : (Matrix I I K)ˣ)
    (hT : (T.val.map σ).transpose * H.val * T.val = H'.val)
    (u : unitaryGroup σ H') :
    (groupEquiv σ H H' T hT u).val = T * u.val * T⁻¹ := rfl

def unitReindex (e : I ≃ J) : (Matrix I I K)ˣ ≃* (Matrix J J K)ˣ :=
  Units.mapEquiv (Matrix.reindexRingEquiv K e).toMulEquiv

theorem reindex_mem_iff (e : I ≃ J) (σ : K ≃+* K) (H u : (Matrix I I K)ˣ) :
    unitReindex e u ∈ unitaryGroup σ (unitReindex e H) ↔ u ∈ unitaryGroup σ H := by
  let R := Matrix.reindexRingEquiv K e
  have hmap (X : Matrix I I K) : ((R X).map σ).transpose = R ((X.map σ).transpose) := by
    ext i j
    rfl
  rw [mem_unitaryGroup, mem_unitaryGroup]
  change ((R u.val).map σ).transpose * R H.val * R u.val = R H.val ↔ _
  rw [hmap, ← map_mul, ← map_mul]
  exact R.injective.eq_iff

def reindexEquiv (e : I ≃ J) (σ : K ≃+* K) (H : (Matrix I I K)ˣ) :
    unitaryGroup σ H ≃* unitaryGroup σ (unitReindex e H) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (unitReindex e) (reindex_mem_iff e σ H)

/-- Identity-form unitary groups in any two actual equivalent index sets. -/
def standardReindexEquiv (e : I ≃ J) (σ : K ≃+* K) :
    unitaryGroup σ (1 : (Matrix I I K)ˣ) ≃* unitaryGroup σ (1 : (Matrix J J K)ˣ) :=
  (reindexEquiv e σ 1).trans
    (MulEquiv.subgroupCongr (by rw [map_one]))

end Feit.HermitianIsometryGroupEquivR3
