import Feit.SourceUnitaryLowerOriginalPointsR7
import Feit.QuadraticUnitarySubalgebraSchemeR7

/-! Original finite GU points of the SAME represented lower F-group, with
its literal ambient inclusion. Non-isomorphism follows from the proved
proper original finite subgroup; no finite-point density is invoked. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerSchemeR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryRationalAlgebraR7 SourceUnitaryRationalSubgroupR6
open SourceUnitaryLowerOriginalPointsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (hn : 0<n) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
local notation "B" => algebra F L d n lam hn hLang K e w

def originalPointEquiv :
    ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSchemeR7.group (Fin n) F K hquad B).X) ≃*
        rationalL F L d n lam hn hLang K hquad e w :=
  (QuadraticUnitarySubalgebraSchemeR7.pointEquiv (Fin n) F K hquad B (CommAlgCat.of F F)).trans
    (originalEquiv F L d n lam hn hLang K hquad e w).symm

theorem originalPointEquiv_inclusion
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSchemeR7.group (Fin n) F K hquad B).X) :
    (originalPointEquiv F L d n lam hn hLang K hquad e w f).val =
      (QuadraticUnitaryOriginalEquivalenceR7.equivGU F K hquad n).symm
        (QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)
          (f ≫ (QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad B).hom.hom)) := by
  rw [QuadraticUnitarySubalgebraSchemeR7.inclusion_point]
  rfl

theorem inclusion_not_isIso (hn3 : 3≤n)
    (i j : Index L (inverseFrobenius F L) d n lam) (hij : w i≠w j) :
    ¬ IsIso (QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad B).hom.hom := by
  intro hi
  letI := hi
  apply (lowerPoints_proper F L d n lam hn hLang K hquad e w hn3 i j hij).ne
  apply top_unique
  intro g _
  let f := (QuadraticUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)).symm g
  have hf : ∃ p : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSchemeR7.group (Fin n) F K hquad B).X,
      p ≫ (QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad B).hom.hom=f :=
    ⟨f ≫ inv (QuadraticUnitarySubalgebraSchemeR7.inclusion (Fin n) F K hquad B).hom.hom,by simp⟩
  have hg := (QuadraticUnitarySubalgebraSchemeR7.factors_iff (Fin n) F K hquad B
    (CommAlgCat.of F F) f).mp hf
  simpa only [f,MulEquiv.apply_symm_apply] using hg

end Feit.SourceUnitaryLowerSchemeR7
