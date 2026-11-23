import Feit.FiniteTorusDeterminantLabelsR5
import Feit.FiniteTorusCommonLevelLabelsR3

/-! The actual determinant-line action is independent of the sufficiently
divisible finite level used for dual labels. Both orbit and partition-label
compatibility follow from the constructed norm tower and proved descent.
No character-formula or source-scalar identification is a premise. -/

noncomputable section
namespace Feit.FiniteTorusDeterminantCommonLevelR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m M n : ℕ) (hm : 0 < m) (hM : 0 < M) (hdiv : m ∣ M)
  (hcover : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ m)

theorem boundedEquiv_common (ell : Characters φ 1 ℂ) (o : BoundedDualOrbits φ m ℂ n) :
    FiniteTorusCommonLevelOrbitsR3.boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
      (FiniteTorusDeterminantOrbitsR5.boundedEquiv φ m ℂ n ell o) =
    FiniteTorusDeterminantOrbitsR5.boundedEquiv φ M ℂ n ell
      (FiniteTorusCommonLevelOrbitsR3.boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o) :=
  FiniteTorusDeterminantOrbitsR5.boundedEquiv_inflate φ m ℂ M n hm hdiv
    (ScalarTorusNormDivisorsR3.normTo_surjective_of_power L φ Q hφ M m hM hm
      hdiv (hQ m hm).2) ell o

variable [Finite (fixedTorus φ m)] [Finite (fixedTorus φ M)]

theorem labelsEquiv_common (ell : Characters φ 1 ℂ) (lam : Labels φ m ℂ n) :
    FiniteTorusCommonLevelLabelsR3.labelsEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
      (FiniteTorusDeterminantLabelsR5.labelsEquiv φ m ℂ n ell lam) =
    FiniteTorusDeterminantLabelsR5.labelsEquiv φ M ℂ n ell
      (FiniteTorusCommonLevelLabelsR3.labelsEquiv L φ Q hφ hQ m M n hm hM hdiv hcover lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨a, rfl⟩ :=
    (FiniteTorusCommonLevelOrbitsR3.boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover).surjective o
  rw [FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply,
    FiniteTorusDeterminantLabelsR5.labelsEquiv_val,
    FiniteTorusDeterminantLabelsR5.labelsEquiv_val,
    FiniteTorusDeterminantOrbitsR5.boundedEquiv_symm,
    FiniteTorusDeterminantOrbitsR5.boundedEquiv_symm,
    ← boundedEquiv_common L φ Q hφ hQ m M n hm hM hdiv hcover,
    FiniteTorusCommonLevelLabelsR3.labelsEquiv_apply]

end Feit.FiniteTorusDeterminantCommonLevelR5
