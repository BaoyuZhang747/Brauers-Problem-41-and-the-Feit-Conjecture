import Feit.SourceLinearRegularCharacterCoverR8

/-! The entire scalar centralizer is retained inside the SAME source
character-stabilizer extension and its lower subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.SourceLinearRegularCentralizerR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalWeightSubgroupR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam→ℤ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

open SourceLinearRegularWordCoverR8

open SourceLinearRegularCharacterCoverR8
variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)] [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

include hKL in
theorem scalars_le_B (hn3 : 3≤n) (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : StandardLinearRegularExtensionR8.Extension F n p) :
    StandardLinearRegularExtensionR8.scalars F n p≤B F L d n lam hn hLang w p chi a t := by
  intro x hx
  exact ⟨StandardLinearRegularExtensionR8.scalars_le_stabilizer F n p hKL hn3 chi hx,
    SourceLinearRegularWordCoverR8.scalars_le_B0 F L d n lam hn hLang w p a t hx⟩

include hKL in
theorem centralizer_inter_A (hn3 : 3≤n) (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : StandardLinearRegularExtensionR8.Extension F n p) :
    Subgroup.centralizer ((StandardLinearRegularExtensionR8.special F n p).range : Set (StandardLinearRegularExtensionR8.Extension F n p))⊓
      A F n p chi a t=StandardLinearRegularExtensionR8.scalars F n p := by
  have hcent : Subgroup.centralizer ((StandardLinearRegularExtensionR8.special F n p).range : Set (StandardLinearRegularExtensionR8.Extension F n p))=
      (StandardLinearRegularExtensionR8.action F n p).ker :=
    RegularSemilinearCoverR8.centralizer_special (SpecialLinearGroup.toGL)
      (RegularGroupConjugationR7.Linear.action F n) (StandardLinearRegularActionR8.productAction F (Fin n) p) (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
      (RegularGroupConjugationR7.Linear.inclusion_injective F n)
      (RegularGroupConjugationR7.Linear.action_square F n) (StandardLinearRegularActionR8.square F (Fin n) p)
  rw [hcent,StandardLinearRegularExtensionR8.action_kernel F n p hKL hn3]
  apply inf_eq_left.mpr
  intro x hx
  refine ⟨StandardLinearRegularExtensionR8.scalars_le_stabilizer F n p hKL hn3 chi hx,?_⟩
  obtain ⟨c,rfl⟩ := hx
  exact Subgroup.mem_sup_left ⟨_,rfl⟩

end Feit.SourceLinearRegularCentralizerR8
