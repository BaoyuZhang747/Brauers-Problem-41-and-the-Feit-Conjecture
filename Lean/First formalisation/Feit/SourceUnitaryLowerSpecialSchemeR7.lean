import Feit.SourceUnitaryLowerOriginalPointsR7
import Feit.QuadraticUnitarySubalgebraSpecialInclusionR7

/-! Original finite SU points of the SAME represented lower F-group, with
its literal ambient inclusion. Non-isomorphism follows from the proved
proper original finite subgroup; no finite-point density is invoked. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerSpecialSchemeR7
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
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B).X) ≃*
        rationalM F L d n lam hn hLang K hquad e w :=
  (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv (Fin n) F K hquad B (CommAlgCat.of F F)).trans
    (originalSpecialEquiv F L d n lam hn hLang K hquad e w).symm

theorem originalPointEquiv_inclusion
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B).X) :
    (originalPointEquiv F L d n lam hn hLang K hquad e w f).val =
      (QuadraticUnitaryOriginalEquivalenceR7.equivSU F K hquad n).symm
        (QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)
          (f ≫ (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B).hom.hom)) := by
  rw [QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion_point]
  rfl

theorem inclusion_not_isIso (hn3 : 3≤n)
    (i j : Index L (inverseFrobenius F L) d n lam) (hij : w i≠w j) :
    ¬ IsIso (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B).hom.hom := by
  intro hi
  letI := hi
  apply (lowerSpecialPoints_proper F L d n lam hn hLang K hquad e w hn3 i j hij).ne
  apply top_unique
  intro g _
  let f := (QuadraticSpecialUnitaryAffineR7.pointEquiv (Fin n) F K hquad (CommAlgCat.of F F)).symm g
  have hf : ∃ p : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group (Fin n) F K hquad B).X,
      p ≫ (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B).hom.hom=f :=
    ⟨f ≫ inv (QuadraticUnitarySubalgebraSpecialInclusionR7.inclusion (Fin n) F K hquad B).hom.hom,by simp⟩
  have hg := (QuadraticUnitarySubalgebraSpecialInclusionR7.factors_iff (Fin n) F K hquad B
    (CommAlgCat.of F F) f).mp hf
  simpa only [f,MulEquiv.apply_symm_apply,QuadraticUnitarySubalgebraSpecialR7.points,
    lowerSpecialPoints,lowerPoints] using hg

end Feit.SourceUnitaryLowerSpecialSchemeR7
