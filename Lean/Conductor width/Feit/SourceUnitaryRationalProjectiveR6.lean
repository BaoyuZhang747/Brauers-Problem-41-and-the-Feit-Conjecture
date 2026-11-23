import Feit.SourceUnitaryRationalGraphSubgroupR6
import Feit.FullProjectiveCentralizerTransportR6

/-! The literal inverse matrix coordinates are a faithful homomorphism.
They preserve actual scalar matrices and carry the SAME standard GU source
point back to its original diagonal matrix. Hence the actual full projective
centralizer in standard GU (and its SU preimage) lies in the rational
all-pair weight subgroup. No rational properness or Levi recognition. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalProjectiveR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelAllGraphWeightsR6 ScalarLabelWeightedSupportR6
open SourceUnitaryRationalSubgroupR6 SourceUnitaryRationalGraphSubgroupR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def matrixPullback : GeneralLinearGroup (Fin n) K →*
    GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L :=
  (reindexGL F L d n lam).symm.toMonoidHom.comp
    ((MulAut.conj (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)).symm.toMonoidHom.comp
      (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom))

theorem matrixPullback_apply (g : GeneralLinearGroup (Fin n) K) :
    matrixPullback F L d n lam hn hLang K e g =
      (reindexGL F L d n lam).symm
        ((SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)⁻¹*
          FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom g*
            SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) := rfl

theorem matrixPullback_injective : Function.Injective (matrixPullback F L d n lam hn hLang K e) :=
  (reindexGL F L d n lam).symm.injective.comp
    ((MulAut.conj (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)).symm.injective.comp
      (FiniteFieldFixedMatricesR3.unitEmbedding_injective e.toRingHom))

theorem matrixPullback_back (g : standardGU F K hquad n) :
    matrixPullback F L d n lam hn hLang K e g.val =
      backMatrix F L d n lam hn hLang K hquad e g := rfl

theorem matrixPullback_scalar (c : Kˣ) :
    matrixPullback F L d n lam hn hLang K e (GeneralLinearGroup.scalar (Fin n) c) =
      GeneralLinearGroup.scalar _ (Units.map e.toMonoidHom c) := by
  have he : FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (GeneralLinearGroup.scalar (Fin n) c) =
        GeneralLinearGroup.scalar (Fin n) (Units.map e.toMonoidHom c) :=
    GeneralLinearGroup.map_scalar e.toRingHom c
  apply (reindexGL F L d n lam).injective
  rw [matrixPullback_apply,MulEquiv.apply_symm_apply,
    SourceUnitaryLangActionsR6.reindexGL_scalar,he]
  rw [← GeneralLinearGroup.scalar_commute (Units.map e.toMonoidHom c)
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)⁻¹]
  simp [mul_assoc]

theorem matrixPullback_sourcePoint :
    matrixPullback F L d n lam hn hLang K e
      (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val =
        matrix L (inverseFrobenius F L) d n lam := by
  rw [matrixPullback_back,← inverse_matrix]
  change ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
    (SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
      (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam))).val = _
  rw [MulEquiv.symm_apply_apply]
  rfl

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=
    weight L (inverseFrobenius F L) d n lam x)

theorem fullCentralizer_le :
    (FullProjectiveCentralizerR6.fullCentralizer K (Fin n)
      (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val).comap
        (standardGU F K hquad n).subtype ≤ subgroupL F L d n lam hn hLang K hquad e z hgraph := by
  intro g hg
  apply (mem_rationalL F L d n lam hn hLang K hquad e _ g).mpr
  have hp := FullProjectiveCentralizerTransportR6.map_mem
    (matrixPullback F L d n lam hn hLang K e) (Units.map e.toMonoidHom)
    (matrixPullback_scalar F L d n lam hn hLang K e)
    (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val g.val hg
  rw [matrixPullback_sourcePoint,matrixPullback_back] at hp
  exact ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam z.val hgraph hp

theorem special_fullCentralizer_le :
    ((FullProjectiveCentralizerR6.fullCentralizer K (Fin n)
      (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val).comap
        (standardGU F K hquad n).subtype).comap (toGU F K hquad n) ≤
      subgroupM F L d n lam hn hLang K hquad e z hgraph := by
  rw [subgroupM_eq_comap]
  exact Subgroup.comap_mono (fullCentralizer_le F L d n lam hn hLang K hquad e z hgraph)

end Feit.SourceUnitaryRationalProjectiveR6
