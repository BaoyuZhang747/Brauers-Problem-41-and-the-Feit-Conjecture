import Feit.JordanStringMatrixReindexR3
import Feit.CenteredUnitaryFiltrationR2

/-! The constructed signed Hermitian form is preserved by reordering equal
strings: its coefficients depend on actual length and position, not on a
choice of row names. This gives actual full and filtered unitary group maps. -/

noncomputable section
namespace Feit.JordanStringHermitianReindexR3
open CenteredJordanSumR2 JordanStringReindexR3 JordanStringMatrixReindexR3
open CenteredStringHermitianR2 CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))

theorem reversal_eq (i : Index lengths') :
    indexEquiv lengths lengths' e hlen (reversal lengths' i) =
      reversal lengths (indexEquiv lengths lengths' e hlen i) := by
  rcases i with ⟨t, i⟩
  change (⟨e t, (finCongr (hlen t)) i.rev⟩ : Index lengths) =
    ⟨e t, ((finCongr (hlen t)) i).rev⟩
  apply congrArg (Sigma.mk (e t))
  apply Fin.ext
  simp only [Fin.val_rev]
  change lengths' t - (i.val + 1) = lengths (e t) - (i.val + 1)
  exact congrArg (fun d : ℕ => d - (i.val + 1)) (hlen t)

omit [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem coefficients_eq (i : Index lengths') :
    coefficients F K hquad lengths (indexEquiv lengths lengths' e hlen i) =
      coefficients F K hquad lengths' i := by
  rcases i with ⟨t, i⟩
  simp only [coefficients, indexEquiv_apply,
    SignedHermitianStringCoefficientsR2.entryCoefficient, hlen]
  rfl

theorem hermitianForm_eq :
    matrixEquiv K lengths lengths' e hlen (hermitianForm F K hquad lengths') =
      hermitianForm F K hquad lengths := by
  ext i j
  obtain ⟨i, rfl⟩ := (indexEquiv lengths lengths' e hlen).surjective i
  obtain ⟨j, rfl⟩ := (indexEquiv lengths lengths' e hlen).surjective j
  rw [matrixEquiv_apply, hermitianForm_apply, hermitianForm_apply,
    ← reversal_eq lengths lengths' e hlen i, coefficients_eq F K hquad lengths lengths' e hlen i]
  simp only [(indexEquiv lengths lengths' e hlen).injective.eq_iff]

theorem transpose_map (σ : K → K) (X : SourceMatrix K lengths') :
    ((matrixEquiv K lengths lengths' e hlen X).map σ).transpose =
      matrixEquiv K lengths lengths' e hlen (X.map σ).transpose := by
  ext i j
  rfl

theorem unitary_mem_iff (u : (SourceMatrix K lengths')ˣ) :
    unitEquiv K lengths lengths' e hlen u ∈ unitarySubgroup F K hquad lengths ↔
      u ∈ unitarySubgroup F K hquad lengths' := by
  rw [mem_unitarySubgroup, mem_unitarySubgroup,
    isHUnitary_iff_gram F K hquad lengths _ (unitEquiv K lengths lengths' e hlen u).isUnit,
    isHUnitary_iff_gram F K hquad lengths' _ u.isUnit, unitEquiv_val,
    transpose_map K lengths lengths' e hlen,
    ← hermitianForm_eq F K hquad lengths lengths' e hlen, ← map_mul, ← map_mul]
  exact (matrixEquiv K lengths lengths' e hlen).injective.eq_iff

def unitaryEquiv : unitarySubgroup F K hquad lengths' ≃* unitarySubgroup F K hquad lengths :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (unitEquiv K lengths lengths' e hlen)
    (unitary_mem_iff F K hquad lengths lengths' e hlen)

@[simp] theorem unitaryEquiv_val (u : unitarySubgroup F K hquad lengths') :
    (unitaryEquiv F K hquad lengths lengths' e hlen u).val = unitEquiv K lengths lengths' e hlen u.val := rfl

theorem filtration_mem_iff (a : ℤ) (ha : 0 < a) (u : (SourceMatrix K lengths')ˣ) :
    unitEquiv K lengths lengths' e hlen u ∈ unitaryFiltration F K hquad lengths a ha ↔
      u ∈ unitaryFiltration F K hquad lengths' a ha := by
  change (_ ∈ unitarySubgroup F K hquad lengths ∧
    _ ∈ WeightedUnipotentSubgroupsR2.unitSubgroup K (weights lengths) a ha) ↔
    (_ ∈ unitarySubgroup F K hquad lengths' ∧
    _ ∈ WeightedUnipotentSubgroupsR2.unitSubgroup K (weights lengths') a ha)
  rw [unitary_mem_iff, unit_mem_iff]

def unitaryFiltrationEquiv (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths' a ha ≃* unitaryFiltration F K hquad lengths a ha :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (unitEquiv K lengths lengths' e hlen)
    (filtration_mem_iff F K hquad lengths lengths' e hlen a ha)

@[simp] theorem unitaryFiltrationEquiv_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths' a ha) :
    (unitaryFiltrationEquiv F K hquad lengths lengths' e hlen a ha u).val =
      unitEquiv K lengths lengths' e hlen u.val := rfl

end Feit.JordanStringHermitianReindexR3
