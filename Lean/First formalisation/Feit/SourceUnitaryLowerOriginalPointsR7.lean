import Feit.SourceUnitaryRationalAlgebraR7
import Feit.QuadraticUnitaryOriginalEquivalenceR7
import Feit.QuadraticUnitarySubalgebraPointsR7
import Feit.SourceLinearUnitGroupR7
import Feit.SourceUnitaryRationalProperR6

/-! Exact original finite GU/SU points of the SAME quadratic lower functor.
The tensor right-unit map retains the actual matrix, and both matrix and
inverse conditions are discharged using the original rational subgroup.
No matrix-descent premise or density argument is used for this equality. -/
noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerOriginalPointsR7
open Matrix QuadraticUnitaryOriginalEquivalenceR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

section TensorUnit
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]

def tensorUnitAlg : K ⊗[F] F ≃ₐ[K] K :=
  { tensorUnit F K with
    commutes' := by
      intro k
      exact (tensorUnit F K).apply_symm_apply k }

theorem points_tensorUnit_iff (I : Type*) [Fintype I] [DecidableEq I]
    (B : Subalgebra K (Matrix I I K)) (g : GeneralLinearGroup I (K ⊗[F] F)) :
    GeneralLinearGroup.map (tensorUnitAlg F K).toRingHom g∈
      MatrixSubalgebraUnitFunctorR7.points K K I B ↔
    g∈MatrixSubalgebraUnitFunctorR7.points K (K ⊗[F] F) I B := by
  constructor
  · intro hg
    have ht := MatrixSubalgebraUnitFunctorR7.points_map_mem K K I B (K ⊗[F] F)
      (tensorUnitAlg F K).symm.toAlgHom
      (GeneralLinearGroup.map (tensorUnitAlg F K).toRingHom g) hg
    have he : GeneralLinearGroup.map (tensorUnitAlg F K).symm.toRingHom
        (GeneralLinearGroup.map (tensorUnitAlg F K).toRingHom g)=g := by
      apply Units.ext
      ext i j
      exact (tensorUnitAlg F K).symm_apply_apply (g.val i j)
    exact he ▸ ht
  · exact MatrixSubalgebraUnitFunctorR7.points_map_mem K (K ⊗[F] F) I B K
      (tensorUnitAlg F K).toAlgHom g

theorem originalGU_points_iff (hquad : Module.finrank F K=2) (n : ℕ)
    (B : Subalgebra K (Matrix (Fin n) (Fin n) K)) (g : standardGU F K hquad n) :
    equivGU F K hquad n g∈QuadraticUnitarySubalgebraPointsR7.points (Fin n) F K hquad B F ↔
      g.val.val∈B ∧ g.val.inv∈B := by
  rw [QuadraticUnitarySubalgebraPointsR7.mem_points_iff,
    ← points_tensorUnit_iff F K (Fin n) B]
  have he : GeneralLinearGroup.map (tensorUnitAlg F K).toRingHom
      (equivGU F K hquad n g).val=g.val := by
    change GeneralLinearGroup.map (tensorUnit F K).toRingHom
      (equivGU F K hquad n g).val=g.val
    rw [← equivGU_symm_toGL,MulEquiv.symm_apply_apply]
  rw [he,SourceLinearUnitGroupR7.points_self_iff]

end TensorUnit

open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryRationalAlgebraR7 SourceUnitaryRationalSubgroupR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (hn : 0<n) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)

abbrev lowerPoints := QuadraticUnitarySubalgebraPointsR7.points (Fin n) F K hquad
  (algebra F L d n lam hn hLang K e w) F

def lowerSpecialPoints : Subgroup (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad F) :=
  (lowerPoints F L d n lam hn hLang K hquad e w).comap
    (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad F).subtype

theorem mem_original_iff (g : standardGU F K hquad n) :
    equivGU F K hquad n g∈lowerPoints F L d n lam hn hLang K hquad e w ↔
      g∈rationalL F L d n lam hn hLang K hquad e w := by
  rw [originalGU_points_iff]
  constructor
  · intro hg
    exact (mem_rationalL_iff F L d n lam hn hLang K e hquad w g).mpr hg.1
  · intro hg
    exact ⟨(mem_rationalL_iff F L d n lam hn hLang K e hquad w g).mp hg,
      (mem_rationalL_iff F L d n lam hn hLang K e hquad w g⁻¹).mp
        ((rationalL F L d n lam hn hLang K hquad e w).inv_mem hg)⟩

theorem mem_original_special_iff (g : standardSU F K hquad n) :
    equivSU F K hquad n g∈lowerSpecialPoints F L d n lam hn hLang K hquad e w ↔
      g∈rationalM F L d n lam hn hLang K hquad e w := by
  change (equivSU F K hquad n g).val∈lowerPoints F L d n lam hn hLang K hquad e w ↔ _
  rw [inclusion_square,mem_original_iff,mem_rationalM]

def originalEquiv : rationalL F L d n lam hn hLang K hquad e w ≃*
    lowerPoints F L d n lam hn hLang K hquad e w where
  toFun g := ⟨equivGU F K hquad n g.val,
    (mem_original_iff F L d n lam hn hLang K hquad e w g.val).mpr g.property⟩
  invFun g := ⟨(equivGU F K hquad n).symm g.val,by
    apply (mem_original_iff F L d n lam hn hLang K hquad e w _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((equivGU F K hquad n).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((equivGU F K hquad n).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((equivGU F K hquad n).map_mul g.val k.val)

theorem originalEquiv_val (g : rationalL F L d n lam hn hLang K hquad e w) :
    (originalEquiv F L d n lam hn hLang K hquad e w g).val=equivGU F K hquad n g.val := rfl

def originalSpecialEquiv : rationalM F L d n lam hn hLang K hquad e w ≃*
    lowerSpecialPoints F L d n lam hn hLang K hquad e w where
  toFun g := ⟨equivSU F K hquad n g.val,
    (mem_original_special_iff F L d n lam hn hLang K hquad e w g.val).mpr g.property⟩
  invFun g := ⟨(equivSU F K hquad n).symm g.val,by
    apply (mem_original_special_iff F L d n lam hn hLang K hquad e w _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((equivSU F K hquad n).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((equivSU F K hquad n).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((equivSU F K hquad n).map_mul g.val k.val)

theorem originalSpecialEquiv_val (g : rationalM F L d n lam hn hLang K hquad e w) :
    (originalSpecialEquiv F L d n lam hn hLang K hquad e w g).val=equivSU F K hquad n g.val := rfl

theorem lowerPoints_proper (hn3 : 3≤n)
    (i j : Index L (inverseFrobenius F L) d n lam) (hij : w i≠w j) :
    lowerPoints F L d n lam hn hLang K hquad e w < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro ht
  apply (SourceUnitaryRationalProperR6.rationalL_proper F L d n lam hn hLang K hquad e w hn3 i j hij).ne
  apply top_unique
  intro g _
  apply (mem_original_iff F L d n lam hn hLang K hquad e w g).mp
  rw [ht]
  exact Subgroup.mem_top _

theorem lowerSpecialPoints_proper (hn3 : 3≤n)
    (i j : Index L (inverseFrobenius F L) d n lam) (hij : w i≠w j) :
    lowerSpecialPoints F L d n lam hn hLang K hquad e w < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro ht
  apply (SourceUnitaryRationalProperR6.rationalM_proper F L d n lam hn hLang K hquad e w hn3 i j hij).ne
  apply top_unique
  intro g _
  apply (mem_original_special_iff F L d n lam hn hLang K hquad e w g).mp
  rw [ht]
  exact Subgroup.mem_top _

end Feit.SourceUnitaryLowerOriginalPointsR7
