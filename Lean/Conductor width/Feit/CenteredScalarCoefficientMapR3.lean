import Feit.CenteredScalarTorusLangR3
import Feit.MatrixGraphFrobeniusR3

/-! Entrywise coefficient automorphisms on the actual centered block-scalar
matrix group. This identifies its constructed scalar Frobenius with the
restriction of the genuine ambient matrix Frobenius. -/

noncomputable section
namespace Feit.CenteredScalarCoefficientMapR3
open CenteredJordanSumR2 CenteredBlockScalarCentralizerR3 CenteredInvertibleCentralizerR3

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem coefficients_scalarUnitHom (σ : K ≃+* K) (c : S → Kˣ) :
    MatrixGraphFrobeniusR3.coefficients σ (scalarUnitHom lengths c) =
      scalarUnitHom lengths (fun s => Units.mapEquiv σ.toMulEquiv (c s)) := by
  apply Units.ext
  change (blockScalar lengths (fun s => (c s : K))).map σ =
    blockScalar lengths (fun s => ((Units.mapEquiv σ.toMulEquiv (c s) : Kˣ) : K))
  rw [blockScalar_eq_diagonal, blockScalar_eq_diagonal]
  ext i j
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact map_zero σ

variable (K) [IsAlgClosed K] (hp : ∀ s, 0 < lengths s)
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The actual Frobenius on matrix units agrees with the constructed torus automorphism. -/
theorem coefficients_torus_frobenius (f : ℕ)
    (u : CenteredScalarTorusLangR3.torus K lengths) :
    MatrixGraphFrobeniusR3.coefficients (iterateFrobeniusEquiv K p f) u.val =
      (CenteredScalarTorusLangR3.frobenius K lengths hp p f u).val := by
  obtain ⟨c, rfl⟩ := (CenteredScalarTorusLangR3.coordinates K lengths hp).surjective u
  rw [CenteredScalarTorusLangR3.frobenius_coordinates]
  exact coefficients_scalarUnitHom lengths (iterateFrobeniusEquiv K p f) c

end Feit.CenteredScalarCoefficientMapR3
