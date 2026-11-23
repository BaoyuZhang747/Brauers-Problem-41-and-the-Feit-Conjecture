import Feit.TypeA4PairWordRootCentralizerR22
import Feit.TypeA4PairRootWordCoverageR22

/-! Every original root admits one literal word-conjugated parameter hom.
The SAME word is retained for every parameter and torus character. Its
nonzero parameters centralize the original order-five point precisely on
the original two A4 root sets. No independence of the chosen word or
generation/classification of the whole centralizer is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOriginalRootCentralizerR22
open TypeADiagonalLatticesR8 TypeA4PairGlueLatticeR20
open TypeA4PairRootDatumR21 TypeA4PairQuarterTurnReflectionWordR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairTorusMatricesR21 TypeA4PairOrderFiveMatrixPointR21
open TypeA4PairWordRootCentralizerR22 TypeA4PairRootWordCoverageR22

attribute [local instance] rootFintype

variable {k : Type*} [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem exists_original_root_parameter (r : Root) :
    ∃ w : List (Fin 8), ∃ i : Fin 8,
      r.val = wordAction w (basisRoot i).val ∧
      Function.Injective (wordRootHom k w i) ∧
      (∀ a : k, wordRootHom k w i (Multiplicative.ofAdd a) ∈ rootGenerated k) ∧
      (∀ (t : glued →+ Additive kˣ) (a : k),
        torusUnit k t * wordRootHom k w i (Multiplicative.ofAdd a) *
            (torusUnit k t)⁻¹ =
          wordRootHom k w i (Multiplicative.ofAdd ((t r.val).toMul.val * a))) ∧
      (∀ a : k,
        Commute (matrixPoint hζ) (wordRootHom k w i (Multiplicative.ofAdd a)) ↔
          a = 0 ∨
            (∃ j l : Fin 5, j ≠ l ∧ r.val.val = (root (Fin 5) j l, 0)) ∨
            (∃ j l : Fin 5, j ≠ l ∧ r.val.val = (0, root (Fin 5) j l))) := by
  obtain ⟨w, i, hr⟩ := exists_word_basisRoot r
  refine ⟨w, i, hr, wordRootHom_injective k w i, wordRootHom_mem k w i, ?_, ?_⟩
  · intro t a
    rw [hr]
    exact torus_wordRootHom_conjugation k w t i a
  · intro a
    simpa only [← hr] using matrixPoint_commute_wordRootHom_labels hζ w i a

end Feit.TypeA4PairOriginalRootCentralizerR22
