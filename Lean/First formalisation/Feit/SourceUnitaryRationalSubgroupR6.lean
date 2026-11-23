import Feit.SourceUnitaryLangDescentR6
import Feit.SubgroupCoordinateSquareR6

/-! Actual rational subgroups from the SAME corrected-F fixed universal
weight centralizer and the SAME registered-Lang coordinates. The GU image
and determinant-one SU image have literal matrix membership criteria and
the latter is exactly the toGU preimage of the former. Weights are actual
integer functions; later source wrappers supply their proved stability.
No rational properness, determinant surjectivity or Levi recognition. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalSubgroupR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open SourceUnitaryFixedReindexR6 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 SubgroupCoordinateSquareR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def backMatrix (g : standardGU F K hquad n) :
    GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L :=
  (reindexGL F L d n lam).symm
    ((SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)⁻¹*
      FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g.val*
        SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)

theorem inverse_matrix (g : standardGU F K hquad n) :
    ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm g).val =
      backMatrix F L d n lam hn hLang K hquad e g := by
  apply (reindexGL F L d n lam).injective
  change reindexGL F L d n lam
    ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm g).val =
    reindexGL F L d n lam ((reindexGL F L d n lam).symm _)
  rw [MulEquiv.apply_symm_apply]
  have he := SourceUnitaryLangDescentR6.equiv_embedding F L d n lam hn hLang K hquad e
    ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm g)
  rw [MulEquiv.apply_symm_apply] at he
  rw [he]
  simp [mul_assoc]

variable (w : Index L (inverseFrobenius F L) d n lam → ℤ)

def sourceSubgroup : Subgroup (fixedSubgroup (corrected F L d n lam)) :=
  (GeneralLinearWeightCentralizerR6.centralizer _ w L).comap
    (fixedSubgroup (corrected F L d n lam)).subtype

def rationalL : Subgroup (standardGU F K hquad n) :=
  (sourceSubgroup F L d n lam w).map
    (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).toMonoidHom

def sourceSpecialSubgroup : Subgroup (SourceUnitaryLangCoordinatesR6.sourceSpecial F L d n lam) :=
  (sourceSubgroup F L d n lam w).comap (SourceUnitaryLangCoordinatesR6.toSourceFixed F L d n lam)

def rationalM : Subgroup (standardSU F K hquad n) :=
  (sourceSpecialSubgroup F L d n lam w).map
    (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e).toMonoidHom

theorem mem_rationalL (g : standardGU F K hquad n) :
    g∈rationalL F L d n lam hn hLang K hquad e w ↔
      backMatrix F L d n lam hn hLang K hquad e g∈
        GeneralLinearWeightCentralizerR6.centralizer _ w L := by
  rw [rationalL,mem_image]
  change ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm g).val∈
    GeneralLinearWeightCentralizerR6.centralizer _ w L ↔ _
  rw [inverse_matrix]

theorem mem_rationalL_matrix (g : standardGU F K hquad n) :
    g∈rationalL F L d n lam hn hLang K hquad e w ↔
      ∀ i j,w i≠w j → (backMatrix F L d n lam hn hLang K hquad e g).val i j=0 := by
  rw [mem_rationalL,GeneralLinearWeightCentralizerR6.mem_centralizer]

theorem rationalM_eq_comap :
    rationalM F L d n lam hn hLang K hquad e w =
      (rationalL F L d n lam hn hLang K hquad e w).comap (toGU F K hquad n) := by
  apply image_comap (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e)
    (sourceSubgroup F L d n lam w)
    (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad e)
    (SourceUnitaryLangCoordinatesR6.toSourceFixed F L d n lam) (toGU F K hquad n)
  intro x
  exact (SourceUnitaryLangCoordinatesR6.specialToStandard_toGU F L d n lam K hquad e
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
    (SourceUnitaryLangDescentR6.solution_equation F L d n lam hn hLang) x).symm

theorem mem_rationalM (g : standardSU F K hquad n) :
    g∈rationalM F L d n lam hn hLang K hquad e w ↔
      toGU F K hquad n g∈rationalL F L d n lam hn hLang K hquad e w := by
  rw [rationalM_eq_comap]
  rfl

theorem mem_rationalM_matrix (g : standardSU F K hquad n) :
    g∈rationalM F L d n lam hn hLang K hquad e w ↔
      ∀ i j,w i≠w j →
        (backMatrix F L d n lam hn hLang K hquad e (toGU F K hquad n g)).val i j=0 := by
  rw [mem_rationalM,mem_rationalL_matrix]

end Feit.SourceUnitaryRationalSubgroupR6
