import Feit.SpecialLinearGraphNonInnerR7
import Feit.StandardLinearStabilizerImageR7

/-! The actual pure graph has nonidentity image in the quotient by GL
conjugations. The matrix obstruction is input-free; the already registered
automorphism generation input is used only to identify the quotient kernel. -/

noncomputable section
namespace Feit.StandardLinearGraphQuotientR7
open Matrix StandardLinearStabilizerImageR7

variable (F I : Type) [Field F] [Fintype I] [DecidableEq I]

theorem graph_not_mem_innerDiagonal (hn : 3≤Fintype.card I) :
    StandardLinearAutomorphismsR3.graph F I∉innerDiagonal F I := by
  rintro ⟨B,hB⟩
  exact SpecialLinearGraphNonInnerR7.graph_ne_conjugation I F hn B hB.symm

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Finite F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

include p hKL in
theorem projection_graph_ne_one (hn : 3≤Fintype.card I) :
    projection F I (StandardLinearAutomorphismsR3.graph F I)≠1 := by
  intro h
  have hm : StandardLinearAutomorphismsR3.graph F I∈
      Subgroup.normalClosure (innerDiagonal F I : Set (MulAut (SpecialLinearGroup I F))) :=
    (QuotientGroup.eq_one_iff _).mp h
  rw [denominator_eq_innerDiagonal F I p hKL hn] at hm
  exact graph_not_mem_innerDiagonal F I hn hm

end Feit.StandardLinearGraphQuotientR7
