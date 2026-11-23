import Feit.E8CubicOriginalLatticeOrthogonalityR51
import Mathlib.Tactic.FinCases

/-! The original Gram-matrix join after choosing integral bases of the
two complementary kernels. Evenness gives both diagonal factors of two;
actual kernel orthogonality gives the two zero blocks. Positivity and
unimodularity are retained on this same coordinate family. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLatticeGramR51
open Polynomial E8CubicOriginalLatticeOrthogonalityR51
  E8CubicOriginalLatticeSplitR51

theorem original_adapted_gram_contradiction
    {V : Type*} [AddCommGroup V] [Module ℤ V]
    (w : Module.End ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hB : ∀ x y, B (w x) (w y) = B x y)
    (hsym : ∀ x y, B x y = B y x) (heven : ∀ x, Even (B x x))
    (e : Fin 2 ⊕ Fin 6 → V)
    (h6 : ∀ i, aeval w (cyclotomic 6 ℤ) (e (Sum.inl i)) = 0)
    (h14 : ∀ j, aeval w (cyclotomic 14 ℤ) (e (Sum.inr j)) = 0)
    (hpositive : 0 < Matrix.det (fun i j : Fin 2 => B (e (Sum.inl i)) (e (Sum.inl j))))
    (hunimodular : Matrix.det (fun i j => B (e i) (e j)) = 1) : False := by
  obtain ⟨a, ha⟩ := heven (e (Sum.inl 0))
  obtain ⟨c, hc⟩ := heven (e (Sum.inl 1))
  have ha' : B (e (Sum.inl 0)) (e (Sum.inl 0)) = 2 * a := by omega
  have hc' : B (e (Sum.inl 1)) (e (Sum.inl 1)) = 2 * c := by omega
  let b := B (e (Sum.inl 0)) (e (Sum.inl 1))
  let D : Matrix (Fin 6) (Fin 6) ℤ := fun i j => B (e (Sum.inr i)) (e (Sum.inr j))
  have hblock : (fun i j : Fin 2 => B (e (Sum.inl i)) (e (Sum.inl j))) =
      (!![2 * a, b; b, 2 * c] : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha'
    · rfl
    · exact hsym _ _
    · exact hc'
  have hmatrix : (fun i j => B (e i) (e j)) =
      Matrix.fromBlocks (!![2 * a, b; b, 2 * c] : Matrix (Fin 2) (Fin 2) ℤ)
        (0 : Matrix (Fin 2) (Fin 6) ℤ) (0 : Matrix (Fin 6) (Fin 2) ℤ) D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact congrFun (congrFun hblock i) j
    · exact original_kernel_orthogonality w B hB _ _ (h6 i) (h14 j)
    · rw [hsym]
      exact original_kernel_orthogonality w B hB _ _ (h6 j) (h14 i)
    · rfl
  rw [hblock] at hpositive
  rw [hmatrix] at hunimodular
  exact original_positive_even_unimodular_block_impossible a b c D hpositive hunimodular

end Feit.E8CubicOriginalLatticeGramR51
