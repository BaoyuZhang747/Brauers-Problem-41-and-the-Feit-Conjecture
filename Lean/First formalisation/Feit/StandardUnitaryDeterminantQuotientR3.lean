import Feit.StandardUnitaryUnipotentSubgroupR3
import Feit.FiniteFieldPowerIndexR3
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The determinant quotient of the literal identity-Gram finite GU by
its original SU inclusion. The existing K-unit-valued determinant and its
kernel are reused. A genuine diagonal unit supplies every norm-one value
in positive dimension. No source-specific twist or character statement is
an input to these group facts.
-/

noncomputable section
namespace Feit.StandardUnitaryDeterminantQuotientR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)

theorem determinant_mem_normOne (u : standardGU F K hquad n) :
    StandardUnitaryUnipotentSubgroupR3.determinant F K hquad n u ∈ normOneUnits F K hquad := by
  rw [mem_normOneUnits]
  have h := congrArg Matrix.det ((mem_standardGU F K hquad n u.val).mp u.property)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  change ((sigma F K hquad).mapMatrix u.val.val).det * u.val.val.det = 1 at h
  rw [← (sigma F K hquad).map_det u.val.val] at h
  exact h

def determinantHom : standardGU F K hquad n →* normOneUnits F K hquad :=
  (StandardUnitaryUnipotentSubgroupR3.determinant F K hquad n).codRestrict _
    (determinant_mem_normOne F K hquad n)

@[simp] theorem determinantHom_val (u : standardGU F K hquad n) :
    (determinantHom F K hquad n u).val =
      StandardUnitaryUnipotentSubgroupR3.determinant F K hquad n u := rfl

@[simp] theorem determinantHom_matrix_value (u : standardGU F K hquad n) :
    ((determinantHom F K hquad n u).val : K) = u.val.val.det := rfl

@[simp] theorem determinantHom_toGU (u : standardSU F K hquad n) :
    determinantHom F K hquad n (toGU F K hquad n u) = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact ((mem_standardSU F K hquad n u.val).mp u.property).2

abbrev specialImage : Subgroup (standardGU F K hquad n) := (toGU F K hquad n).range

theorem determinantHom_ker : (determinantHom F K hquad n).ker = specialImage F K hquad n := by
  change (determinantHom F K hquad n).ker = (toGU F K hquad n).range
  rw [← StandardUnitaryUnipotentSubgroupR3.determinant_ker]
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact Subtype.ext_iff

instance specialImage_normal : (specialImage F K hquad n).Normal :=
  StandardUnitaryUnipotentSubgroupR3.specialUnitaryImage_normal F K hquad n

/-- One prescribed diagonal entry, with its actual inverse matrix. -/
def diagonalUnit (i : Fin n) (z : Kˣ) : (Matrix (Fin n) (Fin n) K)ˣ where
  val := Matrix.diagonal (fun j => if j = i then (z : K) else 1)
  inv := Matrix.diagonal (fun j => if j = i then (↑(z⁻¹) : K) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext j
    split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext j
    split_ifs <;> simp

theorem diagonalUnit_mem (i : Fin n) (z : normOneUnits F K hquad) :
    diagonalUnit K n i z.val ∈ standardGU F K hquad n := by
  rw [mem_standardGU]
  change ((Matrix.diagonal _).map (sigma F K hquad)).transpose * Matrix.diagonal _ = 1
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  funext j
  by_cases h : j = i
  · simpa only [h, if_true, Pi.one_apply] using (mem_normOneUnits F K hquad z.val).mp z.property
  · simp [h]

def diagonalInGU (i : Fin n) (z : normOneUnits F K hquad) : standardGU F K hquad n :=
  ⟨diagonalUnit K n i z.val, diagonalUnit_mem F K hquad n i z⟩

@[simp] theorem determinantHom_diagonalInGU (i : Fin n) (z : normOneUnits F K hquad) :
    determinantHom F K hquad n (diagonalInGU F K hquad n i z) = z := by
  apply Subtype.ext
  apply Units.ext
  change (Matrix.diagonal (fun j => if j = i then (z.val : K) else 1)).det = _
  simp

include hquad in
theorem determinantHom_surjective (hn : 0 < n) : Function.Surjective (determinantHom F K hquad n) :=
  fun z => ⟨diagonalInGU F K hquad n ⟨0, hn⟩ z,
    determinantHom_diagonalInGU F K hquad n ⟨0, hn⟩ z⟩

theorem determinant_range (hn : 0 < n) :
    (StandardUnitaryUnipotentSubgroupR3.determinant F K hquad n).range = normOneUnits F K hquad := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact determinant_mem_normOne F K hquad n u
  · intro hz
    obtain ⟨u, hu⟩ := determinantHom_surjective F K hquad n hn ⟨z, hz⟩
    exact ⟨u, congrArg Subtype.val hu⟩

def quotientEquiv (hn : 0 < n) : standardGU F K hquad n ⧸ specialImage F K hquad n ≃*
    normOneUnits F K hquad :=
  (QuotientGroup.quotientMulEquivOfEq (determinantHom_ker F K hquad n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (determinantHom F K hquad n)
      (determinantHom_surjective F K hquad n hn))

@[simp] theorem quotientEquiv_mk (hn : 0 < n) (u : standardGU F K hquad n) :
    quotientEquiv F K hquad n hn (QuotientGroup.mk' (specialImage F K hquad n) u) =
      determinantHom F K hquad n u := rfl

theorem quotient_isCyclic (hn : 0 < n) : IsCyclic (standardGU F K hquad n ⧸ specialImage F K hquad n) := by
  let : Finite K := finite_extension F K hquad
  exact isCyclic_of_injective (quotientEquiv F K hquad n hn).toMonoidHom
    (quotientEquiv F K hquad n hn).injective

theorem specialImage_index (hn : 0 < n) : (specialImage F K hquad n).index = Nat.card F + 1 := by
  change Nat.card (standardGU F K hquad n ⧸ specialImage F K hquad n) = _
  rw [Nat.card_congr (quotientEquiv F K hquad n hn).toEquiv,
    FiniteFieldPowerIndexR3.normOneUnits_card]

end Feit.StandardUnitaryDeterminantQuotientR3
