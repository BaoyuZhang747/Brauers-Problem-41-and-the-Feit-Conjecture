import Feit.TrialityUnipotentOddTorusR33

/-! The two actual Frobenius actions on the manuscript's rotation torus.
The square root of -1 and the norm-surjective scalar action are constructed
in the same algebraically closed field. No torus action is a cited input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentOddFrobeniusR33
open Matrix TrialityUnipotentOddCoordinatesR33
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteTorusNormR3 ScalarTorusNormR3
open scoped MatrixGroups

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem exists_rotation_norm_data (f : ℕ) (hf : 0 < f) (h2 : (2 : L) ≠ 0) :
    ∃ (i : L) (hi : i ^ 2 = -1) (tau : MulAut Lˣ),
      (∀ z : Lˣ, rotation i hi h2 (tau z) =
        SpecialLinearGroup.map (qFrobeniusEquiv F L).toRingHom (rotation i hi h2 z)) ∧
      tau (-1) = -1 ∧ Function.Surjective (norm tau 1 f) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : 0 < 2)
  have hsi : qFrobeniusEquiv F L i = i ∨ qFrobeniusEquiv F L i = -i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    calc
      (qFrobeniusEquiv F L i) ^ 2 = qFrobeniusEquiv F L (i ^ 2) := (map_pow _ _ _).symm
      _ = -1 := by rw [hi, map_neg, map_one]
      _ = i ^ 2 := hi.symm
  rcases hsi with hfixed | hnegated
  · refine ⟨i, hi, scalarFrobenius F L, ?_, ?_, linear_norm_surjective F L 1 f hf⟩
    · intro z
      exact (rotation_map_fixed i hi h2 (qFrobeniusEquiv F L) hfixed z).symm
    · apply Units.ext
      change qFrobeniusEquiv F L (-1) = -1
      rw [map_neg, map_one]
  · refine ⟨i, hi, inverseFrobenius F L, ?_, ?_, unitary_norm_surjective F L 1 f hf⟩
    · intro z
      exact (rotation_map_negated i hi h2 (qFrobeniusEquiv F L) hnegated z).symm
    · apply Units.ext
      simp only [inverseFrobenius_val, Units.val_neg, Units.val_one]
      rw [← qFrobeniusEquiv_apply F L, map_neg, map_one, inv_neg, inv_one]

end Feit.TrialityUnipotentOddFrobeniusR33
