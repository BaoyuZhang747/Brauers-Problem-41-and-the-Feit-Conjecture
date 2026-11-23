import Feit.SourceLinearSpecialGroupR7
import Feit.MatrixSubalgebraSpecialAmbientSchemeR7

/-! The ORIGINAL rational M is the rational point group of the actual
constructed closed F-subgroup of SL. Distinct source weight fibres give
properness of that actual SL scheme inclusion. No Levi or density premise. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLinearSpecialAmbientR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalAlgebraR7 SourceLinearRationalWeightSubgroupR6
open FiniteClassicalLangStatementR6 MatrixSubalgebraSpecialAmbientSchemeR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)

theorem original_inclusion_isClosedImmersion :
    IsClosedImmersion (ambientInclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom.left :=
  ambientInclusion_isClosedImmersion F (Fin n) (algebra F L d n lam hn hLang w)

theorem original_inclusion_point
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (algebra F L d n lam hn hLang w)).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv F (Fin n) (CommAlgCat.of F F)
      (f ≫ (ambientInclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom)=
      (SourceLinearSpecialGroupR7.originalPointEquiv F L d n lam hn hLang w f).val :=
  ambientPointEquiv_inclusion F (Fin n) (algebra F L d n lam hn hLang w) (CommAlgCat.of F F) f

theorem original_inclusion_not_isIso
    (i j : Index L (scalarFrobenius F L) d n lam) (hij : w i≠w j) :
    ¬ IsIso (ambientInclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom := by
  apply ambientInclusion_not_isIso
  rw [SourceLinearSpecialGroupR7.points_eq_original]
  exact ne_of_lt (rationalM_proper F L d n lam hn hLang w i j hij)

end Feit.SourceLinearSpecialAmbientR7
