import Feit.SourceUnitaryRegularNormalizationR8
import Feit.RegularExtensionNormalizationR8
import Feit.SourceUnitaryRegularCharacterCoverR8
import Feit.SourceUnitaryRationalProjectiveR6

/-! The original regular B0 has EXACT regular intersection L, and its
character-stabilizer intersection has EXACT special preimage M. The word
subgroup projectively fixes the SAME source point; the full L need not. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedRegularIntersectionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "actG" => StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e
variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (inverseFrobenius F L) d n lam x)
  (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b1 k1 c1 hc1 hLang K hquad e f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b2 k2 c2 hc2 hLang K hquad e f
local notation "KW" => Subgroup.closure ({a,t}:Set Ext)
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p a t

include hq in
theorem words_normalize : KW≤Subgroup.normalizer ((LL).map reg : Set Ext) := by
  apply RegularExtensionNormalizationR8.subgroup_normalizes reg actG LL
  · intro x g
    exact RegularSemilinearExtensionR8.special_conjugation (MonoidHom.id (standardGU F K hquad n))
      (MulAut.conj : (standardGU F K hquad n)→*MulAut (standardGU F K hquad n))
      (StandardUnitaryRegularActionR8.regularAction F K hquad n p) (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
      (fun _ _ h=>h) (fun _ _=>rfl) (fun _ _=>rfl) x g
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · intro g
      exact SourceUnitaryRegularNormalizationR8.mixed_mem F L p d n lam hn hLang K hquad e f hq b1 k1 c1 hc1 z hgraph g
    · intro g
      exact SourceUnitaryRegularNormalizationR8.mixed_mem F L p d n lam hn hLang K hquad e f hq b2 k2 c2 hc2 z hgraph g

include hq in
theorem words_regular : KW⊓(reg).range≤(LL).map reg := by
  rintro x ⟨hx,g,rfl⟩
  have hp := SourceUnitaryRegularPointR8.closure_pair_sourceWord F L p d n lam hn hLang K hquad e f hq
    b1 k1 c1 hc1 b2 k2 c2 hc2 (reg g) hx
  rw [StandardUnitaryRegularMatrixR8.projective_mk,StandardUnitaryRegularMatrixR8.action_regular] at hp
  have hcentral : g.val∈FullProjectiveCentralizerR6.fullCentralizer K (Fin n) (s).val := by
    change ProjGenLinGroup.mk g.val∈Subgroup.centralizer {ProjGenLinGroup.mk (s).val}
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hp' : ProjGenLinGroup.mk g.val*ProjGenLinGroup.mk (s).val*(ProjGenLinGroup.mk g.val)⁻¹=ProjGenLinGroup.mk (s).val := by
      change ProjGenLinGroup.mk (g.val*(s).val*g.val⁻¹)=ProjGenLinGroup.mk (s).val at hp
      simpa only [map_mul,map_inv] using hp
    exact mul_inv_eq_iff_eq_mul.mp hp'
  exact ⟨g,(SourceUnitaryRationalProjectiveR6.fullCentralizer_le F L d n lam hn hLang K hquad e z hgraph) hcentral,rfl⟩

include hq in
theorem B0_regular_intersection : B0⊓(reg).range=(LL).map reg :=
  RegularSubgroupKernelR8.regular_intersection reg LL KW
    (words_normalize F L p d n lam hn hLang K hquad e f hq z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2) (words_regular F L p d n lam hn hLang K hquad e f hq z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2)

include hq in
theorem B0_regular_preimage : (B0).comap reg=LL :=
  RegularSubgroupKernelR8.regular_preimage reg LL KW
    (words_normalize F L p d n lam hn hLang K hquad e f hq z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2) (words_regular F L p d n lam hn hLang K hquad e f hq z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2)
    (StandardUnitaryRegularExtensionR8.regular_injective F K hquad n p)

include hq in
theorem B_special_preimage (chi : Irr (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n)) :
    (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t).comap sp=MM := by
  ext u
  constructor
  · intro hu
    have hL : (CenteredStandardSpecialUnitaryR3.toGU F K hquad n) u∈LL :=
      (B0_regular_preimage F L p d n lam hn hLang K hquad e f hq z hgraph b1 k1 c1 hc1 b2 k2 c2 hc2).le hu.2
    exact (SourceUnitaryRationalSubgroupR6.mem_rationalM F L d n lam hn hLang K hquad e W u).mpr hL
  · intro hu
    refine ⟨?_,?_⟩
    · exact RegularCharacterSeriesSupplementR7.inner_character (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) Ext sp
        (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
        (StandardUnitaryRegularExtensionR8.action F K hquad n p)
        (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p) u chi
    · apply Subgroup.mem_sup_left
      exact ⟨(CenteredStandardSpecialUnitaryR3.toGU F K hquad n) u,(SourceUnitaryRationalSubgroupR6.mem_rationalM F L d n lam hn hLang K hquad e W u).mp hu,rfl⟩

end Feit.SourceUnitaryMixedRegularIntersectionR8
