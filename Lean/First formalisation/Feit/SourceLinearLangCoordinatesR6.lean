import Feit.SourceLinearFixedReindexR6

/-! Exact coordinates from an ACTUAL supplied Lang solution. The SAME
original multiplicity-index source and its corrected Frobenius fixed group
are transported into the original GL and SL over F, through the SAME
algebraMap F L. No solution existence or universal Lang input is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearLangCoordinatesR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3
open ScalarLabelProjectiveCentralizerR6 SourceLinearFrobeniusCentralizerR6
open LangFixedTransporterR3 InnerTwistFixedCoordinatesR6
open StandardLinearFixedPointsR6 FiniteClassicalLangStatementR6
open SourceLinearFixedReindexR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (h : GeneralLinearGroup (Fin n) L)
  (hLang : h⁻¹ * linearFrobenius F L n h = permutation F L d n lam)

def fixedToStandard : fixedSubgroup (corrected F L d n lam) ≃*
    GeneralLinearGroup (Fin n) F :=
  (fixedReindex F L d n lam).trans
    ((fixedConjugation (linearFrobenius F L n) (permutation F L d n lam) h hLang).trans
      (StandardLinearFixedPointsR6.equiv F L n).symm)

theorem fixedToStandard_embedding (g : fixedSubgroup (corrected F L d n lam)) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (fixedToStandard F L d n lam h hLang g) =
        h * reindexGL F L d n lam g.val * h⁻¹ :=
  StandardLinearFixedPointsR6.equiv_symm_embedding F L n
    (fixedConjugation (linearFrobenius F L n) (permutation F L d n lam) h hLang
      (fixedReindex F L d n lam g))

theorem fixedToStandard_det_unit (g : fixedSubgroup (corrected F L d n lam)) :
    Units.map (algebraMap F L).toMonoidHom
      (GeneralLinearGroup.det (fixedToStandard F L d n lam h hLang g)) =
        GeneralLinearGroup.det g.val := by
  rw [← StandardLinearFixedPointsR6.equiv_det_unit F L n]
  change GeneralLinearGroup.det
    ((StandardLinearFixedPointsR6.equiv F L n)
      ((StandardLinearFixedPointsR6.equiv F L n).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  exact (fixedConjugation_determinant (linearFrobenius F L n) (permutation F L d n lam)
    h hLang GeneralLinearGroup.det (fixedReindex F L d n lam g)).trans
      (fixedReindex_det F L d n lam g)

theorem fixedToStandard_det (g : fixedSubgroup (corrected F L d n lam)) :
    algebraMap F L (fixedToStandard F L d n lam h hLang g).val.det = g.val.val.det :=
  congrArg Units.val (fixedToStandard_det_unit F L d n lam h hLang g)

def sourceSpecial : Subgroup
    (GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :=
  fixedSubgroup (corrected F L d n lam) ⊓ GeneralLinearGroup.det.ker

theorem mem_sourceSpecial (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    g ∈ sourceSpecial F L d n lam ↔ corrected F L d n lam g = g ∧ g.val.det = 1 := by
  simp only [sourceSpecial, Subgroup.mem_inf, mem_fixedSubgroup, MonoidHom.mem_ker, Units.ext_iff]
  rfl

def toSourceFixed : sourceSpecial F L d n lam →* fixedSubgroup (corrected F L d n lam) where
  toFun g := ⟨g.val, g.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def specialHom : sourceSpecial F L d n lam →* SpecialLinearGroup (Fin n) F where
  toFun g := ⟨(fixedToStandard F L d n lam h hLang (toSourceFixed F L d n lam g)).val, by
    apply (algebraMap F L).injective
    rw [map_one, fixedToStandard_det]
    exact ((mem_sourceSpecial F L d n lam g.val).mp g.property).2⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg Units.val
      (map_one ((fixedToStandard F L d n lam h hLang).toMonoidHom.comp (toSourceFixed F L d n lam)))
  map_mul' g k := by
    apply Subtype.ext
    exact congrArg Units.val
      (map_mul ((fixedToStandard F L d n lam h hLang).toMonoidHom.comp (toSourceFixed F L d n lam)) g k)

theorem specialHom_toGL (g : sourceSpecial F L d n lam) :
    SpecialLinearGroup.toGL (specialHom F L d n lam h hLang g) =
      fixedToStandard F L d n lam h hLang (toSourceFixed F L d n lam g) := by
  apply Units.ext
  rfl

theorem specialHom_bijective : Function.Bijective (specialHom F L d n lam h hLang) := by
  constructor
  · intro g k he
    have hu := congrArg SpecialLinearGroup.toGL he
    rw [specialHom_toGL, specialHom_toGL] at hu
    have hv := (fixedToStandard F L d n lam h hLang).injective hu
    apply Subtype.ext
    exact congrArg (fun u : fixedSubgroup (corrected F L d n lam) => u.val) hv
  · intro g
    let u := (fixedToStandard F L d n lam h hLang).symm (SpecialLinearGroup.toGL g)
    have hu : u.val.val.det = 1 := by
      rw [← fixedToStandard_det F L d n lam h hLang u]
      change algebraMap F L
        ((fixedToStandard F L d n lam h hLang)
          ((fixedToStandard F L d n lam h hLang).symm (SpecialLinearGroup.toGL g))).val.det = 1
      rw [MulEquiv.apply_symm_apply]
      change algebraMap F L (g : Matrix (Fin n) (Fin n) F).det = 1
      rw [g.property, map_one]
    let v : sourceSpecial F L d n lam :=
      ⟨u.val, (mem_sourceSpecial F L d n lam u.val).mpr ⟨u.property, hu⟩⟩
    refine ⟨v, ?_⟩
    apply SpecialLinearGroup.toGL_injective
    rw [specialHom_toGL]
    exact (fixedToStandard F L d n lam h hLang).apply_symm_apply (SpecialLinearGroup.toGL g)

def specialToStandard : sourceSpecial F L d n lam ≃* SpecialLinearGroup (Fin n) F :=
  MulEquiv.ofBijective (specialHom F L d n lam h hLang)
    (specialHom_bijective F L d n lam h hLang)

theorem specialToStandard_toGL (g : sourceSpecial F L d n lam) :
    SpecialLinearGroup.toGL (specialToStandard F L d n lam h hLang g) =
      fixedToStandard F L d n lam h hLang (toSourceFixed F L d n lam g) :=
  specialHom_toGL F L d n lam h hLang g

theorem specialToStandard_embedding (g : sourceSpecial F L d n lam) :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (SpecialLinearGroup.toGL (specialToStandard F L d n lam h hLang g)) =
        h * reindexGL F L d n lam g.val * h⁻¹ := by
  rw [specialToStandard_toGL]
  exact fixedToStandard_embedding F L d n lam h hLang (toSourceFixed F L d n lam g)

def sourcePoint : GeneralLinearGroup (Fin n) F :=
  fixedToStandard F L d n lam h hLang (fixedSourcePoint F L d n lam)

theorem sourcePoint_embedding :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (sourcePoint F L d n lam h hLang) =
      h * reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam) * h⁻¹ :=
  fixedToStandard_embedding F L d n lam h hLang (fixedSourcePoint F L d n lam)

end Feit.SourceLinearLangCoordinatesR6
