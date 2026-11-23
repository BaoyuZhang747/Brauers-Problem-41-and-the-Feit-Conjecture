import Feit.StandardRegularPrimeSchemeR8
import Feit.SourceLinearSpecialRegularWordR8

/-! The original chosen special-left word is realized by its literal polynomial
SL scheme endomorphism. All commutative test algebras and the exact original
finite SL/SU action are retained. No power relation is asserted here. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearPrimeSchemeR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang

section Word
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang b k c hc
local notation "Y" => (a).left
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)

def psi : G ⟶ G := StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k

theorem all_algebra_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    Matrix.SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A
      (x ≫ (psi F L p d n lam hn hLang b k c hc).hom.hom))=
      GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) Y) A*
        MatrixSemilinearBaseChangeR8.frobenius (Fin n) A
          (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b 1
          (Matrix.SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A x))*
        (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) Y) A)⁻¹ :=
  SpecialLinearCorrectedPrimeSchemeR8.point_toGL L (Fin n) p k b 1 _ A x

theorem finite_point (x : SpecialLinearGroup (Fin n) F) :
    StandardRegularPrimeSchemeR8.Linear.originalPoint F L n x ≫ (psi F L p d n lam hn hLang b k c hc).hom.hom=
      StandardRegularPrimeSchemeR8.Linear.originalPoint F L n
        (StandardLinearRegularExtensionR8.action F n p a x) := by
  exact StandardRegularPrimeSchemeR8.Linear.finite_point F L n p Y b k x

end Word
end Feit.SourceLinearPrimeSchemeR8
