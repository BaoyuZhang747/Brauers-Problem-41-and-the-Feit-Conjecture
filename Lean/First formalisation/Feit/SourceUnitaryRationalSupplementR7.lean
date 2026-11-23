import Feit.WeightCentralizerRegularSupplementR7
import Feit.SourceUnitaryConcretePrimalR7
import Feit.SourceUnitaryRationalProjectiveR6
import Feit.ProjectiveBlockFixedQuotientR7

/-! The original regular GU subgroup contains the entire ambient scalar group
and supplements SU, in every characteristic. Determinants are matched by the
actual fixed diagonal norm lift through the SAME original h and K embedding. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalSupplementR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 SourceUnitaryFixedReindexR6
open SourceUnitaryRationalSubgroupR6 SourceUnitaryLangDescentR6
open SourceUnitaryConcretePrimalR7 GeneralLinearWeightCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open LangFixedTransporterR3 WeightCentralizerRegularSupplementR7
open ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "T" => equiv F L d n lam hn hLang K hquad iK

theorem scalar_mem (c : Kˣ) (g : standardGU F K hquad n)
    (hg : g.val=GeneralLinearGroup.scalar (Fin n) c) :
    g∈rationalL F L d n lam hn hLang K hquad iK w := by
  rw [mem_rationalL,←SourceUnitaryRationalProjectiveR6.matrixPullback_back,hg,
    SourceUnitaryRationalProjectiveR6.matrixPullback_scalar]
  exact ProjectiveBlockFixedQuotientR7.scalar_mem S L w _

theorem scalars_le :
    (GeneralLinearGroup.scalar (Fin n) : Kˣ →* GeneralLinearGroup (Fin n) K).range.comap
      (standardGU F K hquad n).subtype ≤rationalL F L d n lam hn hLang K hquad iK w := by
  rintro g ⟨c,hc⟩
  exact scalar_mem F L d n lam hn hLang K hquad iK w c g hc.symm

theorem special_intersection :
    (rationalM F L d n lam hn hLang K hquad iK w).map (toGU F K hquad n)=
      rationalL F L d n lam hn hLang K hquad iK w ⊓ (toGU F K hquad n).range := by
  ext g
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨(mem_rationalM F L d n lam hn hLang K hquad iK w s).mp hs,⟨s,rfl⟩⟩
  · rintro ⟨hg,s,rfl⟩
    exact ⟨s,(mem_rationalM F L d n lam hn hLang K hquad iK w s).mpr hg,rfl⟩

def toBlock : rationalL F L d n lam hn hLang K hquad iK w →* GeneralLinearGroup (Fin n) L :=
  (reindexGL F L d n lam).toMonoidHom.comp
    ((fixedSubgroup (corrected F L d n lam)).subtype.comp
      ((T).symm.toMonoidHom.comp (rationalL F L d n lam hn hLang K hquad iK w).subtype))

theorem toBlock_apply (g : rationalL F L d n lam hn hLang K hquad iK w) :
    toBlock F L d n lam hn hLang K hquad iK w g=reindexGL F L d n lam ((T).symm g.val).val := rfl

theorem toBlock_embedding (g : rationalL F L d n lam hn hLang K hquad iK w) :
    FiniteFieldFixedMatricesR3.unitEmbedding iK.toRingHom g.val.val=
      solution F L d n lam hn hLang * toBlock F L d n lam hn hLang K hquad iK w g *
        (solution F L d n lam hn hLang)⁻¹ := by
  have h := equiv_embedding F L d n lam hn hLang K hquad iK ((T).symm g.val)
  rw [MulEquiv.apply_symm_apply] at h
  exact h

theorem toBlock_fixed (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : rationalL F L d n lam hn hLang K hquad iK w) :
    matrixFrobenius F L n (SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw).permutation (SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw).graph
      (toBlock F L d n lam hn hLang K hquad iK w g)=toBlock F L d n lam hn hLang K hquad iK w g := by
  exact (reindex_corrected F L d n lam ((T).symm g.val).val).symm.trans
    (congrArg (reindexGL F L d n lam) ((T).symm g.val).property)

theorem toBlock_mem (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : rationalL F L d n lam hn hLang K hquad iK w) :
    toBlock F L d n lam hn hLang K hquad iK w g∈centralizer (Fin n) (SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw).weight L := by
  apply (mem_block_iff F L d n lam hn w hw _).mpr
  change ((T).symm g.val).val ∈ centralizer S w L
  rw [SourceUnitaryRationalSubgroupR6.inverse_matrix]
  exact (mem_rationalL F L d n lam hn hLang K hquad iK w g.val).mp g.property

theorem exists_matching_det (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : standardGU F K hquad n) :
    ∃l : rationalL F L d n lam hn hLang K hquad iK w,
      GeneralLinearGroup.det l.val.val=GeneralLinearGroup.det g.val := by
  letI : Nonempty S := index_nonempty L (inverseFrobenius F L) d n lam hn
  let g₀ := (T).symm g
  have hg₀ : WeightCentralizerFrobeniusPowerR6.ambient S L E true
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) g₀.val=g₀.val := by
    rw [←SourceUnitaryCentralizerLangR7.corrected_eq_ambient]
    exact g₀.property
  obtain ⟨c,hc,hd⟩ := fixed_matching_det S L F w E hw
    (Classical.choice (inferInstance : Nonempty S)) true g₀.val hg₀
  have hcf : corrected F L d n lam c.val=c.val := by
    rw [SourceUnitaryCentralizerLangR7.corrected_eq_ambient]
    exact hc
  let c₀ : fixedSubgroup (corrected F L d n lam) := ⟨c.val,hcf⟩
  refine ⟨⟨T c₀,⟨c₀,c.property,rfl⟩⟩,?_⟩
  apply Units.ext
  apply iK.injective
  calc
    iK (T c₀).val.val.det=c.val.val.det :=
      SourceUnitaryLangCoordinatesR6.fixedToStandard_det F L d n lam K hquad iK
        (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang) c₀
    _ = g₀.val.val.det := congrArg Units.val hd
    _ = iK g.val.val.det := by
      have h := SourceUnitaryLangCoordinatesR6.fixedToStandard_det F L d n lam K hquad iK
        (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang) g₀
      change iK (T ((T).symm g)).val.val.det=g₀.val.val.det at h
      rw [MulEquiv.apply_symm_apply] at h
      exact h.symm

theorem exists_special_factor (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) (g : standardGU F K hquad n) :
    ∃s : standardSU F K hquad n,∃l : rationalL F L d n lam hn hLang K hquad iK w,
      g=toGU F K hquad n s*l.val := by
  obtain ⟨l,hl⟩ := exists_matching_det F L d n lam hn hLang K hquad iK w hw g
  let v : standardGU F K hquad n := g*l.val⁻¹
  have hd : GeneralLinearGroup.det v.val=1 := by
    change GeneralLinearGroup.det (g.val*l.val.val⁻¹)=1
    rw [map_mul,map_inv,hl,mul_inv_cancel]
  let s : standardSU F K hquad n := ⟨v.val,(mem_standardSU F K hquad n v.val).mpr
    ⟨v.property,congrArg Units.val hd⟩⟩
  have hs : toGU F K hquad n s=v := rfl
  refine ⟨s,l,?_⟩
  rw [hs]
  exact (inv_mul_cancel_right g l.val).symm

theorem special_sup (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) : (toGU F K hquad n).range ⊔ rationalL F L d n lam hn hLang K hquad iK w=⊤ := by
  apply top_unique
  intro g _
  obtain ⟨s,l,rfl⟩ := exists_special_factor F L d n lam hn hLang K hquad iK w hw g
  exact Subgroup.mul_mem _
    ((show (toGU F K hquad n).range ≤ (toGU F K hquad n).range ⊔ rationalL F L d n lam hn hLang K hquad iK w from le_sup_left) ⟨s,rfl⟩)
    ((show rationalL F L d n lam hn hLang K hquad iK w ≤ (toGU F K hquad n).range ⊔ rationalL F L d n lam hn hLang K hquad iK w from le_sup_right) l.property)

end Feit.SourceUnitaryRationalSupplementR7
