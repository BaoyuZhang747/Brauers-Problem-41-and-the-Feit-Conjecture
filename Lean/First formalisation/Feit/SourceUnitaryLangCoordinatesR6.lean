import Feit.SourceUnitaryFixedReindexR6
import Feit.SourceUnitaryFixedSourcePointR6

/-! Explicit-witness coordinates with no universal Lang input.
An actual given solution h transports
the SAME original source matrix, fixed group and determinant-one subgroup.
No solution existence or source-specific conjugator input is asserted. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLangCoordinatesR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open InnerTwistFixedCoordinatesR6 StandardUnitaryFixedPointsR6
open SourceUnitaryFixedReindexR6 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (h : GeneralLinearGroup (Fin n) L)
  (hLang : h⁻¹*standardF F L n h=permutation F L d n lam)

def fixedToStandard : fixedSubgroup (corrected F L d n lam) ≃* standardGU F K hquad n :=
  (fixedReindex F L d n lam).trans
    ((fixedConjugation (standardF F L n) (permutation F L d n lam) h hLang).trans
      (StandardUnitaryFixedPointsR6.equiv F L n K hquad e).symm)

theorem fixedToStandard_embedding (g : fixedSubgroup (corrected F L d n lam)) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (fixedToStandard F L d n lam K hquad e h hLang g).val =
        h*reindexGL F L d n lam g.val*h⁻¹ := by
  exact StandardUnitaryFixedPointsR6.equiv_symm_embedding F L n K hquad e
    (fixedConjugation (standardF F L n) (permutation F L d n lam) h hLang
      (fixedReindex F L d n lam g))

theorem fixedToStandard_det_unit (g : fixedSubgroup (corrected F L d n lam)) :
    Units.map e.toMonoidHom
      (GeneralLinearGroup.det (fixedToStandard F L d n lam K hquad e h hLang g).val) =
        GeneralLinearGroup.det g.val := by
  rw [← StandardUnitaryFixedPointsR6.equiv_det_unit F L n K hquad e]
  change GeneralLinearGroup.det
    ((StandardUnitaryFixedPointsR6.equiv F L n K hquad e)
      ((StandardUnitaryFixedPointsR6.equiv F L n K hquad e).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  exact (fixedConjugation_determinant (standardF F L n) (permutation F L d n lam)
    h hLang GeneralLinearGroup.det (fixedReindex F L d n lam g)).trans
      (fixedReindex_det F L d n lam g)

theorem fixedToStandard_det (g : fixedSubgroup (corrected F L d n lam)) :
    e (fixedToStandard F L d n lam K hquad e h hLang g).val.val.det = g.val.val.det :=
  congrArg Units.val (fixedToStandard_det_unit F L d n lam K hquad e h hLang g)

def sourceSpecial : Subgroup (GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :=
  fixedSubgroup (corrected F L d n lam) ⊓ GeneralLinearGroup.det.ker

theorem mem_sourceSpecial (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    g∈sourceSpecial F L d n lam ↔ corrected F L d n lam g=g ∧ g.val.det=1 := by
  simp only [sourceSpecial,Subgroup.mem_inf,mem_fixedSubgroup,MonoidHom.mem_ker,Units.ext_iff]
  rfl

def toSourceFixed : sourceSpecial F L d n lam →* fixedSubgroup (corrected F L d n lam) where
  toFun g := ⟨g.val,g.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def specialToStandard : sourceSpecial F L d n lam ≃* standardSU F K hquad n where
  toFun g := ⟨(fixedToStandard F L d n lam K hquad e h hLang
    (toSourceFixed F L d n lam g)).val,
    (mem_standardSU F K hquad n _).mpr ⟨
      (fixedToStandard F L d n lam K hquad e h hLang
        (toSourceFixed F L d n lam g)).property,by
      apply e.injective
      exact (fixedToStandard_det F L d n lam K hquad e h hLang
        (toSourceFixed F L d n lam g)).trans
          (((mem_sourceSpecial F L d n lam g.val).mp g.property).2.trans (map_one e).symm)⟩⟩
  invFun g := ⟨((fixedToStandard F L d n lam K hquad e h hLang).symm
    (toGU F K hquad n g)).val,
    (mem_sourceSpecial F L d n lam _).mpr ⟨
      ((fixedToStandard F L d n lam K hquad e h hLang).symm
        (toGU F K hquad n g)).property,by
      rw [← fixedToStandard_det F L d n lam K hquad e h hLang,
        MulEquiv.apply_symm_apply]
      change e g.val.val.det=1
      rw [((mem_standardSU F K hquad n g.val).mp g.property).2,map_one]⟩⟩
  left_inv g := by
    apply Subtype.ext
    exact congrArg (fun u : fixedSubgroup (corrected F L d n lam) => u.val)
      ((fixedToStandard F L d n lam K hquad e h hLang).symm_apply_apply
      (toSourceFixed F L d n lam g))
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun u : standardGU F K hquad n => u.val)
      ((fixedToStandard F L d n lam K hquad e h hLang).apply_symm_apply
      (toGU F K hquad n g))
  map_mul' g k := by
    apply Subtype.ext
    exact congrArg (fun u : standardGU F K hquad n => u.val)
      ((fixedToStandard F L d n lam K hquad e h hLang).map_mul
      (toSourceFixed F L d n lam g) (toSourceFixed F L d n lam k))

theorem specialToStandard_toGU (g : sourceSpecial F L d n lam) :
    toGU F K hquad n (specialToStandard F L d n lam K hquad e h hLang g) =
      fixedToStandard F L d n lam K hquad e h hLang (toSourceFixed F L d n lam g) := rfl

theorem specialToStandard_embedding (g : sourceSpecial F L d n lam) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (specialToStandard F L d n lam K hquad e h hLang g).val =
        h*reindexGL F L d n lam g.val*h⁻¹ :=
  fixedToStandard_embedding F L d n lam K hquad e h hLang (toSourceFixed F L d n lam g)

def sourcePoint : standardGU F K hquad n :=
  fixedToStandard F L d n lam K hquad e h hLang
    (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam)

theorem sourcePoint_embedding :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (sourcePoint F L d n lam K hquad e h hLang).val =
        h*reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*h⁻¹ :=
  fixedToStandard_embedding F L d n lam K hquad e h hLang
    (SourceUnitaryFixedSourcePointR6.sourcePoint F L d n lam)

end Feit.SourceUnitaryLangCoordinatesR6
