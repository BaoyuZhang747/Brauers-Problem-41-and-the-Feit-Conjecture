import Feit.SourceUnitaryRegularCharacterCoverR8

/-! The entire scalar centralizer is retained inside the SAME source
character-stabilizer extension and its lower subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryRegularCentralizerR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryRationalSubgroupR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (w : Index L (inverseFrobenius F L) d n lam→ℤ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

open SourceUnitaryRegularWordCoverR8

open SourceUnitaryRegularCharacterCoverR8
variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)] [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem scalars_le_B (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n)) (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p≤B F L d n lam hn hLang K hquad e w p chi a t := by
  intro x hx
  exact ⟨StandardUnitaryRegularExtensionR8.scalars_le_stabilizer F K hquad n p hKL hn3 chi hx,
    SourceUnitaryRegularWordCoverR8.scalars_le_B0 F L d n lam hn hLang K hquad e w p a t hx⟩

include hKL in
theorem centralizer_inter_A (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n)) (a t : StandardUnitaryRegularExtensionR8.Extension F K hquad n p) :
    Subgroup.centralizer ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))⊓
      A F K hquad n p chi a t=StandardUnitaryRegularExtensionR8.scalars F K hquad n p := by
  have hcent : Subgroup.centralizer ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))=
      (StandardUnitaryRegularExtensionR8.action F K hquad n p).ker :=
    RegularSemilinearCoverR8.centralizer_special (toGU F K hquad n)
      (RegularGroupConjugationR7.Unitary.action F K hquad n) (StandardUnitaryRegularActionR8.regularAction F K hquad n p) (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
      (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
      (RegularGroupConjugationR7.Unitary.action_square F K hquad n) (StandardUnitaryRegularActionR8.square F K hquad n p)
  rw [hcent,StandardUnitaryRegularExtensionR8.action_kernel F K hquad n p hKL hn3]
  apply inf_eq_left.mpr
  intro x hx
  refine ⟨StandardUnitaryRegularExtensionR8.scalars_le_stabilizer F K hquad n p hKL hn3 chi hx,?_⟩
  obtain ⟨c,rfl⟩ := hx
  exact Subgroup.mem_sup_left ⟨_,rfl⟩

end Feit.SourceUnitaryRegularCentralizerR8
