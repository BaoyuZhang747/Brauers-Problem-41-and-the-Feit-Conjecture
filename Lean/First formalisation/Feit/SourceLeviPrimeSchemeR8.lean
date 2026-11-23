import Feit.SpecialLinearLeviPrimeWordR8
import Feit.SourceLinearPrimeSchemeR8
import Feit.SourceUnitaryPrimeSchemeR8
import Feit.SourceSpecialWordDiagonalR8
import Feit.SourceLinearMixedPairedActionR7
import Feit.SourceUnitaryMixedPairedActionR7

/-! Original selected prime words on the SAME source Levi, for GL and GU.
The actual special-left matrix identity, retained diagonal and literal
orbit/all-pair fiber laws discharge every generic restriction condition.
No independent lower preservation, power or image-equality input is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviPrimeSchemeR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open SpecialLinearCentralizerSchemeR6 SpecialLinearConjugateAmbientSchemeR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (scalarFrobenius F L) d n lam x)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "Y" => unitEmbedding (algebraMap F L) (SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang b k c hc).left
local notation "D" => SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "psiG" => SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang b k c hc

theorem source_matrix_equation :
    Y*permutationUnit L (1:Equiv.Perm (Fin n))*
      StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H=
      H*D*permutationUnit L v := by
  have he : Y=H*D*permutationUnit L v*
      (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ :=
    SourceSpecialWordMatrixR8.Linear.specialLeft_embedding F L p d n lam hn hLang b k c hc
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 := by
    exact map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  rw [hp,mul_one,he]
  group

section Fiber
variable (w : Fin n→ℤ)
  (hv : ∀i j,w (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc i)=
    w (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc j) ↔ w i=w j)

def lowerWord : End (specialGroup L (Fin n) w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L (Fin n) p k b 1 v Y H D
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w) hv

theorem lowerWord_square : lowerWord F L p d n lam hn hLang b k c hc w hv ≫ inclusion L (Fin n) w H=
    inclusion L (Fin n) w H ≫ psiG :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L (Fin n) p k b 1 v Y H D
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w) hv

theorem lowerWord_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Fin n) w).X) :
    (pointEquiv L (Fin n) w A (x ≫ (lowerWord F L p d n lam hn hLang b k c hc w hv).hom.hom)).val=
      SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) A
        (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) D A)
        (SpecialLinearFrobeniusConjugacySchemeR8.operation L (Fin n) p k b A v
          (pointEquiv L (Fin n) w A x).val) :=
  SpecialLinearLeviPrimeWordR8.lowerWord_point L (Fin n) p k b 1 v Y H D
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w) hv A x

end Fiber

local notation "WO" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam ∘ (idx).symm

def orbitPsi : End (specialGroup L (Fin n) WO) :=
  lowerWord F L p d n lam hn hLang b k c hc WO
    (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

theorem orbitPsi_square : orbitPsi F L p d n lam hn hLang b k c hc ≫ inclusion L (Fin n) WO H=
    inclusion L (Fin n) WO H ≫ psiG :=
  lowerWord_square F L p d n lam hn hLang b k c hc WO
    (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "WM" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph ∘ (idx).symm

def mixedPsi : End (specialGroup L (Fin n) WM) :=
  lowerWord F L p d n lam hn hLang b k c hc WM
    (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

theorem mixedPsi_square : mixedPsi F L p d n lam hn hLang b k c hc z hgraph ≫ inclusion L (Fin n) WM H=
    inclusion L (Fin n) WM H ≫ psiG :=
  lowerWord_square F L p d n lam hn hLang b k c hc WM
    (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable [Algebra (ZMod p) K] (f : ℕ)
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Y" => unitEmbedding e.toRingHom (SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f b k c hc).left.val
local notation "D" => SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "psiG" => SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f b k c hc

theorem source_matrix_equation :
    Y*permutationUnit L (1:Equiv.Perm (Fin n))*
      StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H=
      H*D*permutationUnit L v := by
  have he : Y=H*D*permutationUnit L v*
      (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ :=
    SourceSpecialWordMatrixR8.Unitary.specialLeft_embedding F L p d n lam hn hLang K hquad e b k c hc
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 := by
    exact map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  rw [hp,mul_one,he]
  group

section Fiber
variable (w : Fin n→ℤ)
  (hv : ∀i j,w (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc i)=
    w (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc j) ↔ w i=w j)

def lowerWord : End (specialGroup L (Fin n) w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L (Fin n) p k b 1 v Y H D
    (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) w
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w) hv

theorem lowerWord_square : lowerWord F L p d n lam hn hLang K hquad e f b k c hc w hv ≫ inclusion L (Fin n) w H=
    inclusion L (Fin n) w H ≫ psiG :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L (Fin n) p k b 1 v Y H D
    (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) w
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w) hv

theorem lowerWord_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Fin n) w).X) :
    (pointEquiv L (Fin n) w A (x ≫ (lowerWord F L p d n lam hn hLang K hquad e f b k c hc w hv).hom.hom)).val=
      SpecialLinearConjugateCoordinatesR7.conjugation (Fin n) A
        (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) D A)
        (SpecialLinearFrobeniusConjugacySchemeR8.operation L (Fin n) p k b A v
          (pointEquiv L (Fin n) w A x).val) :=
  SpecialLinearLeviPrimeWordR8.lowerWord_point L (Fin n) p k b 1 v Y H D
    (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) w
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w) hv A x

end Fiber

local notation "WO" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam ∘ (idx).symm

def orbitPsi : End (specialGroup L (Fin n) WO) :=
  lowerWord F L p d n lam hn hLang K hquad e f b k c hc WO
    (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

theorem orbitPsi_square : orbitPsi F L p d n lam hn hLang K hquad e f b k c hc ≫ inclusion L (Fin n) WO H=
    inclusion L (Fin n) WO H ≫ psiG :=
  lowerWord_square F L p d n lam hn hLang K hquad e f b k c hc WO
    (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "WM" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph ∘ (idx).symm

def mixedPsi : End (specialGroup L (Fin n) WM) :=
  lowerWord F L p d n lam hn hLang K hquad e f b k c hc WM
    (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

theorem mixedPsi_square : mixedPsi F L p d n lam hn hLang K hquad e f b k c hc z hgraph ≫ inclusion L (Fin n) WM H=
    inclusion L (Fin n) WM H ≫ psiG :=
  lowerWord_square F L p d n lam hn hLang K hquad e f b k c hc WM
    (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

end Unitary

end Feit.SourceLeviPrimeSchemeR8
