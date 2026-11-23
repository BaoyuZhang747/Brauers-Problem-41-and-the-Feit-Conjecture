import Feit.SourceLinearRegularNormalizationR8
import Feit.RegularExtensionNormalizationR8
import Feit.SourceLinearRegularCharacterCoverR8
import Feit.SourceLinearRationalGraphSubgroupR6

/-! The original regular B0 has EXACT regular intersection L, and its
character-stabilizer intersection has EXACT special preimage M. The word
subgroup projectively fixes the SAME source point; the full L need not. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedRegularIntersectionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "actG" => StandardLinearRegularMatrixR8.regularGAction F n p
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang
variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (scalarFrobenius F L) d n lam x)
  (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b1 k1 c1 hc1 hLang
local notation "t" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b2 k2 c2 hc2 hLang
local notation "KW" => Subgroup.closure ({a,t}:Set Ext)
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t

theorem words_normalize : KW≤Subgroup.normalizer ((LL).map reg : Set Ext) := by
  apply RegularExtensionNormalizationR8.subgroup_normalizes reg actG LL
  · intro x g
    exact RegularSemilinearExtensionR8.special_conjugation (MonoidHom.id (GeneralLinearGroup (Fin n) F))
      (MulAut.conj : (GeneralLinearGroup (Fin n) F)→*MulAut (GeneralLinearGroup (Fin n) F))
      (StandardLinearRegularActionR8.productAction F (Fin n) p) (StandardLinearRegularActionR8.productAction F (Fin n) p)
      (fun _ _ h=>h) (fun _ _=>rfl) (fun _ _=>rfl) x g
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · intro g
      exact SourceLinearRegularNormalizationR8.mixed_mem F L p d n lam hn hLang b1 k1 c1 hc1 z hgraph g
    · intro g
      exact SourceLinearRegularNormalizationR8.mixed_mem F L p d n lam hn hLang b2 k2 c2 hc2 z hgraph g

theorem words_regular : KW⊓(reg).range≤(LL).map reg := by
  rintro x ⟨hx,g,rfl⟩
  have hp := SourceLinearRegularPointR8.closure_pair_sourceWord F L p d n lam hn hLang
    b1 k1 c1 hc1 b2 k2 c2 hc2 (reg g) hx
  rw [StandardLinearRegularMatrixR8.projective_mk,StandardLinearRegularMatrixR8.action_regular] at hp
  have hcentral : g∈FullProjectiveCentralizerR6.fullCentralizer F (Fin n) s := by
    change ProjGenLinGroup.mk g∈Subgroup.centralizer {ProjGenLinGroup.mk s}
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hp' : ProjGenLinGroup.mk g*ProjGenLinGroup.mk s*(ProjGenLinGroup.mk g)⁻¹=ProjGenLinGroup.mk s := by
      simpa only [MulAut.conj_apply,map_mul,map_inv] using hp
    exact mul_inv_eq_iff_eq_mul.mp hp'
  exact ⟨g,(SourceLinearRationalGraphSubgroupR6.fullProjective_le F L d n lam hn hLang z.val hgraph) hcentral,rfl⟩

theorem B0_regular_intersection : B0⊓(reg).range=(LL).map reg :=
  RegularSubgroupKernelR8.regular_intersection reg LL KW
    (words_normalize F L p d n lam hn hLang z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2) (words_regular F L p d n lam hn hLang z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2)

theorem B0_regular_preimage : (B0).comap reg=LL :=
  RegularSubgroupKernelR8.regular_preimage reg LL KW
    (words_normalize F L p d n lam hn hLang z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2) (words_regular F L p d n lam hn hLang z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2)
    (StandardLinearRegularExtensionR8.regular_injective F n p)

theorem B_special_preimage (chi : Irr (SpecialLinearGroup (Fin n) F)) :
    (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t).comap sp=MM := by
  ext u
  constructor
  · intro hu
    have hL : (SpecialLinearGroup.toGL) u∈LL :=
      (B0_regular_preimage F L p d n lam hn hLang z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2).le hu.2
    exact (SourceLinearRationalWeightSubgroupR6.mem_rationalM F L d n lam hn hLang W u).mpr hL
  · intro hu
    refine ⟨?_,?_⟩
    · exact RegularCharacterSeriesSupplementR7.inner_character (SpecialLinearGroup (Fin n) F) Ext sp
        (StandardLinearRegularExtensionR8.special_injective F n p)
        (StandardLinearRegularExtensionR8.action F n p)
        (StandardLinearRegularExtensionR8.special_conjugation F n p) u chi
    · apply Subgroup.mem_sup_left
      exact ⟨(SpecialLinearGroup.toGL) u,(SourceLinearRationalWeightSubgroupR6.mem_rationalM F L d n lam hn hLang W u).mp hu,rfl⟩

end Feit.SourceLinearMixedRegularIntersectionR8
