import Feit.FiniteSignedAdamsSchurR6
import Feit.FiniteDualSupportAdamsR6

/-! The actual remaining identity-scalar alphabet is a literal renaming of
the signed Adams power sums. Its Newton determinants and their genuine dual
support product are expanded Schur polynomials with transpose and signs
retained. No character value, functional or multiplicity is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteDualRemainingSchurR6
open MvPolynomial FiniteNewtonDeterminantR3 FiniteSignedAdamsSchurR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open BoundedPermutationOrbitsR3 TorusFourierSupportProjectionR6
open FiniteDualAdamsOneBoxR6 FiniteDualSupportAdamsR6

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (m n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1 ≤ n)

omit [IsAlgClosed L] [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem remainingPower_eq_rename (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    remainingPower L φ m n hn o j =
      rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i))
        ((-1 : ℂ)^(degree φ m ℂ n o*j-1) • psum (Fin n) ℂ (degree φ m ℂ n o*j)) := by
  simp only [remainingPower, map_smul, psum, map_sum, map_pow, rename_X, orbitPower]

variable (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
include hdual in
theorem remaining_diagram (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    diagramExpression (remainingPower L φ m n hn o) μ =
      (-1 : ℂ)^((degree φ m ℂ n o-1)*μ.card) •
        rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i))
          (expand (degree φ m ℂ n o) (FiniteJacobiTrudiR3.schur (Fin n) ℂ μ.transpose)) := by
  have he := congrArg (rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i)))
    (diagram_signed_adams (Fin n) ℂ hdual (degree φ m ℂ n o)
      (degree_bounds φ m ℂ n o).1 μ)
  rw [show rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i))
      (diagramExpression (fun j => (-1 : ℂ)^(degree φ m ℂ n o*j-1) •
        psum (Fin n) ℂ (degree φ m ℂ n o*j)) μ) =
      ((rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i))).restrictScalars ℚ)
      (diagramExpression (fun j => (-1 : ℂ)^(degree φ m ℂ n o*j-1) •
        psum (Fin n) ℂ (degree φ m ℂ n o*j)) μ) from rfl,
    map_diagramExpression] at he
  change diagramExpression (fun j => rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i))
      ((-1 : ℂ)^(degree φ m ℂ n o*j-1) • psum (Fin n) ℂ (degree φ m ℂ n o*j))) μ = _ at he
  simpa only [← remainingPower_eq_rename L φ m n hn, map_smul] using he

variable [Finite (fixedTorus φ m)] (lam : Labels φ m ℂ n)
include hdual in
theorem remaining_product (μ : Support φ m n lam → YoungDiagram) :
    (∏ o : Support φ m n lam, diagramExpression (remainingPower L φ m n hn o.val) (μ o)) =
      (-1 : ℂ)^(∑ o : Support φ m n lam, (supportDegree φ m n lam o-1)*(μ o).card) •
        rename (fun i : Fin n => (fixedAlphabet φ n hn 1, i))
          (∏ o : Support φ m n lam, expand (supportDegree φ m n lam o)
            (FiniteJacobiTrudiR3.schur (Fin n) ℂ (μ o).transpose)) := by
  simp_rw [remaining_diagram L φ m n hn hdual]
  simp only [smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, supportDegree]

end Feit.FiniteDualRemainingSchurR6
