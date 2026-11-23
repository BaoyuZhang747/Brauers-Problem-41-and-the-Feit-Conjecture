import Feit.MatrixSubalgebraUnitSchemeR7
import Feit.SourceLinearRationalAlgebraR7

/-! The actual F-group scheme of the ORIGINAL rational matrix algebra has
exactly the manuscript's previously constructed GL lower subgroup as its
F-points, with the literal ambient inclusion. Properness follows from the
original distinct weight fibres. No finite-point density is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearUnitGroupR7
open MatrixSubalgebraBaseChangeR7 MatrixSubalgebraUnitSchemeR7

theorem baseChange_self_range (F I : Type*) [Field F] [Fintype I] [DecidableEq I]
    (B : Subalgebra F (Matrix I I F)) :
    LinearMap.range (baseChange F F I B).toLinearMap=B.toSubmodule := by
  rw [range_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨b,rfl⟩
    change b.val ∈ B
    exact b.property
  · intro M hM
    apply Submodule.subset_span
    refine ⟨⟨M,hM⟩,?_⟩
    ext i j
    rfl

theorem points_self_iff (F I : Type*) [Field F] [Fintype I] [DecidableEq I]
    (B : Subalgebra F (Matrix I I F)) (g : GeneralLinearGroup I F) :
    g ∈ MatrixSubalgebraUnitFunctorR7.points F F I B ↔ g.val∈B ∧ g.inv∈B := by
  rw [MatrixSubalgebraUnitFunctorR7.mem_points_iff_range,baseChange_self_range]
  rfl

open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalAlgebraR7 SourceLinearRationalWeightSubgroupR6
open FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)

theorem points_eq_original :
    MatrixSubalgebraUnitFunctorR7.points F F (Fin n) (algebra F L d n lam hn hLang w)=
      rationalL F L d n lam hn hLang w := by
  ext g
  rw [points_self_iff]
  constructor
  · intro hg
    exact (mem_rationalL_iff F L d n lam hn hLang w g).mpr hg.1
  · intro hg
    refine ⟨(mem_rationalL_iff F L d n lam hn hLang w g).mp hg,?_⟩
    exact (mem_rationalL_iff F L d n lam hn hLang w g⁻¹).mp
      ((rationalL F L d n lam hn hLang w).inv_mem hg)

def originalPointEquiv :
    ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (unitGroup F (Fin n) (algebra F L d n lam hn hLang w)).X) ≃*
        rationalL F L d n lam hn hLang w :=
  (pointEquiv F (Fin n) (algebra F L d n lam hn hLang w) (CommAlgCat.of F F)).trans
    (MulEquiv.subgroupCongr (points_eq_original F L d n lam hn hLang w))

theorem originalPointEquiv_inclusion
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (unitGroup F (Fin n) (algebra F L d n lam hn hLang w)).X) :
    (originalPointEquiv F L d n lam hn hLang w f).val =
      GeneralLinearAffineGroupR6.pointEquiv F (Fin n) (CommAlgCat.of F F)
        (f ≫ (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom) :=
  (inclusion_point F (Fin n) (algebra F L d n lam hn hLang w) (CommAlgCat.of F F) f).symm

theorem inclusion_not_isIso
    (i j : Index L (scalarFrobenius F L) d n lam) (hij : w i≠w j) :
    ¬ IsIso (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom := by
  intro hi
  letI := hi
  apply (ne_of_lt (rationalL_proper F L d n lam hn hLang w i j hij))
  apply top_unique
  intro g _
  let f := (GeneralLinearAffineGroupR6.pointEquiv F (Fin n) (CommAlgCat.of F F)).symm g
  have hf : ∃ p : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (unitGroup F (Fin n) (algebra F L d n lam hn hLang w)).X,
      p ≫ (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom=f :=
    ⟨f ≫ inv (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom,by simp⟩
  have hg := (factors_iff F (Fin n) (algebra F L d n lam hn hLang w) (CommAlgCat.of F F) f).mp hf
  rw [points_eq_original] at hg
  simpa only [f,MulEquiv.apply_symm_apply] using hg

end Feit.SourceLinearUnitGroupR7
