import Feit.CenteredLinearPairStabilizerR3
import Feit.CenteredLinearCoefficientCharactersR3
import Feit.SourceLinearGraphCharactersR3

/-! Actual coefficient Frobenius and diagonal/GL correction for the source
unipotent staircase. These are concrete automorphisms and factorizations,
not an assumed standard-automorphism classification or supplement record. -/

noncomputable section
namespace Feit.SourceLinearAutomorphismPairR3
open CenteredJordanSumR2 CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open WeightedUnipotentSpecialLinearR2

variable (a : ℕ) (ha : 2 ≤ a) (K : Type*) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def specialLinearFrobenius : MulAut (Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K) :=
  CenteredLinearCoefficientCharactersR3.specialLinearFrobenius p K (uniformLengths 1 a)

theorem specialLinearFrobenius_entry
    (u : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K)
    (i j : Index (uniformLengths 1 a)) : specialLinearFrobenius a K p u i j = (u i j) ^ p :=
  CenteredLinearCoefficientCharactersR3.specialLinearFrobenius_entry p K (uniformLengths 1 a) u i j

theorem frobenius_preserves_actual_subgroup (d : ℤ) (hd : 0 < d)
    (u : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K) :
    specialLinearFrobenius a K p u ∈ specialLinearSubgroup (weights (uniformLengths 1 a)) d hd ↔
      u ∈ specialLinearSubgroup (weights (uniformLengths 1 a)) d hd :=
  LinearCoefficientAutomorphismsR3.specialLinear_mem_iff
    (CenteredLinearCoefficientCharactersR3.primeFrobenius p K).toRingEquiv
    (weights (uniformLengths 1 a)) d hd u

theorem frobenius_theta (v : normal K (uniformLengths 1 a)) :
    theta K (uniformLengths 1 a) p
      (CenteredLinearCoefficientCharactersR3.normalAutomorphism p K (uniformLengths 1 a)
        (CenteredLinearCoefficientCharactersR3.primeFrobenius p K) v) =
      theta K (uniformLengths 1 a) p v :=
  CenteredLinearCoefficientCharactersR3.frobenius_theta_invariant p K (uniformLengths 1 a) v

theorem frobenius_eta (u : upper K (uniformLengths 1 a)) :
    eta K (uniformLengths 1 a) p
      (CenteredLinearCoefficientCharactersR3.filtrationFrobenius p K (uniformLengths 1 a) 1 zero_lt_one u) =
      eta K (uniformLengths 1 a) p u :=
  CenteredLinearCoefficientCharactersR3.frobenius_eta_invariant p K (uniformLengths 1 a) u

include ha in
/-- For each actual GL matrix, the SL inner part and the source stabilizer
part are constructed. The latter is proved to preserve every actual U_d,
the literal theta and the same genuine eta. -/
theorem exists_GL_pair_factor
    (g : (Matrix (Index (uniformLengths 1 a)) (Index (uniformLengths 1 a)) K)ˣ) :
    ∃ (n : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K)
      (s : CenteredLinearPairStabilizerR3.stabilizer K (uniformLengths 1 a)),
      g = Matrix.SpecialLinearGroup.toGL n * s.val ∧
      (∀ u : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K,
        LinearMatrixConjugationR3.specialLinear g u =
          n * LinearMatrixConjugationR3.specialLinear s.val u * n⁻¹) ∧
      (∀ (d : ℤ) (hd : 0 < d) (u : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K),
        LinearMatrixConjugationR3.specialLinear s.val u ∈
            specialLinearSubgroup (weights (uniformLengths 1 a)) d hd ↔
          u ∈ specialLinearSubgroup (weights (uniformLengths 1 a)) d hd) ∧
      (∀ v : normal K (uniformLengths 1 a),
        theta K (uniformLengths 1 a) p
          (CenteredLinearPairStabilizerR3.normalAutomorphism K (uniformLengths 1 a) s v) =
            theta K (uniformLengths 1 a) p v) ∧
      (∀ u : upper K (uniformLengths 1 a),
        eta K (uniformLengths 1 a) p
          (CenteredLinearPairStabilizerR3.filtrationAutomorphism K (uniformLengths 1 a) s 1 zero_lt_one u) =
            eta K (uniformLengths 1 a) p u) := by
  obtain ⟨n, s, hg, hc⟩ := CenteredLinearPairStabilizerR3.exists_specialLinear_stabilizer_factor
    K (uniformLengths 1 a) (SourceLinearGraphCharactersR3.lengths_injective a)
    (SourceLinearGraphCharactersR3.lengths_positive a) (SourceLinearGraphCharactersR3.lastString a ha)
    (SourceLinearGraphCharactersR3.lastString_length a ha) g
  exact ⟨n, s, hg, hc,
    CenteredLinearPairStabilizerR3.specialLinear_mem_iff K (uniformLengths 1 a) s,
    CenteredLinearPairStabilizerR3.theta_invariant K (uniformLengths 1 a) p s,
    CenteredLinearPairStabilizerR3.eta_invariant K (uniformLengths 1 a) p s⟩

end Feit.SourceLinearAutomorphismPairR3
