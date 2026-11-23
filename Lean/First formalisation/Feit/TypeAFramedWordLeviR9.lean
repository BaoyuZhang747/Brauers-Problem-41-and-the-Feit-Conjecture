import Feit.TypeAFramePolynomialConjugationR9
import Feit.WeightCentralizerGraphSemilinearR6

/-! Literal polynomial corrected words preserve the SAME universal
weight centralizer over every coefficient algebra. The frame correction
is constructed from actual Levi frames and fibre-preserving permutations.
No preservation predicate, inverse Frobenius scheme or paired input is used. -/
noncomputable section
namespace Feit.TypeAFramedWordLeviR9
open Matrix GeneralLinearWeightCentralizerR6 MatrixSemilinearBaseChangeR8

variable (I : Type) [Fintype I] [DecidableEq I] (weight : I → ℤ)
  (A : Type) [CommRing A]

theorem word_mem (f : A →+* A) (b : Bool) (g : GeneralLinearGroup I A)
    (hg : g ∈ centralizer I weight A) : word I A f b g ∈ centralizer I weight A := by
  have hp : GeneralLinearGroup.map f g ∈ centralizer I weight A :=
    (GeneralLinearWeightCentralizerR6.map I weight f ⟨g,hg⟩).property
  cases b
  · exact hp
  · exact (WeightCentralizerGraphSemilinearR6.inverseTranspose_mem I weight A _).mpr hp

theorem frobenius_mem (f : A →+* A) (b : Bool) (e : Equiv.Perm I)
    (he : ∀i j, weight (e i)=weight (e j) ↔ weight i=weight j)
    (g : GeneralLinearGroup I A) (hg : g ∈ centralizer I weight A) :
    frobenius I A f b e g ∈ centralizer I weight A := by
  change MatrixPermutationConjugationR3.permutationUnit A e * word I A f b g *
    (MatrixPermutationConjugationR3.permutationUnit A e)⁻¹ ∈ _
  rw [←MatrixPermutationConjugationR3.reindex_units_eq_conjugation]
  exact (WeightCentralizerSemilinearR6.reindex_mem I weight A e he _).mpr
    (word_mem I weight A f b g hg)

variable (L : Type) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]

/-- The coefficient power is used only forwards, even over a nonreduced algebra. -/
theorem matrixWord_mem (k : ℕ) (b : Bool) (e : Equiv.Perm I)
    (he : ∀i j, weight (e i)=weight (e j) ↔ weight i=weight j)
    [Algebra L A] (g : GeneralLinearGroup I A) (hg : g ∈ centralizer I weight A) :
    TypeATorusForwardConjugationR8.matrixWord L I p k b e A g ∈ centralizer I weight A :=
  frobenius_mem I weight A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b e he g hg

variable (J : Type) (step : J → ℕ) (graph : J → Bool) (perm : J → Equiv.Perm I)
  (source : J → J) (H : J → GeneralLinearGroup I L)
  (hperm : ∀j i l, weight (perm j i)=weight (perm j l) ↔ weight i=weight l)
  (hH : ∀j, H j ∈ centralizer I weight L)

include hperm hH in
theorem inner_mem (j : J) :
    TypeAFramePolynomialConjugationR9.inner J I L p step graph perm source H j ∈
      centralizer I weight L := by
  exact (centralizer I weight L).mul_mem (hH j)
    ((centralizer I weight L).inv_mem
      (matrixWord_mem I weight L L p (step j) (graph j) (perm j) (hperm j)
        (H (source j)) (hH (source j))))

include hperm hH in
/-- This is the complete all-algebra Levi guard for the actual framed family. -/
theorem polynomial_mem [Algebra L A] (g : J → GeneralLinearGroup I A)
    (hg : ∀j, g j ∈ centralizer I weight A) (j : J) :
    TypeAFramePolynomialConjugationR9.polynomial J I L p step graph perm source H A g j ∈
      centralizer I weight A := by
  have hi : GeneralLinearGroup.map (algebraMap L A)
      (TypeAFramePolynomialConjugationR9.inner J I L p step graph perm source H j) ∈
      centralizer I weight A :=
    (GeneralLinearWeightCentralizerR6.map I weight (algebraMap L A)
      ⟨_,inner_mem I weight L p J step graph perm source H hperm hH j⟩).property
  exact (centralizer I weight A).mul_mem
    ((centralizer I weight A).mul_mem hi
      (matrixWord_mem I weight A L p (step j) (graph j) (perm j) (hperm j)
        (g (source j)) (hg (source j))))
    ((centralizer I weight A).inv_mem hi)

end Feit.TypeAFramedWordLeviR9
