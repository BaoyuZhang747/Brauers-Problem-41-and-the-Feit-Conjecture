import Feit.SpecialLinearLeviPrimeImageR8
import Feit.SourceLinearRegularSourceWordR8
import Feit.SourceUnitaryRegularSourceWordR8
import Feit.SourceLinearMixedPairedActionR7
import Feit.SourceUnitaryMixedPairedActionR7
import Feit.StandardRegularPrimeSchemeR8

/-! The original UNADJUSTED regular source word restricts to the SAME
all-pair Levi with full schematic image. Its already proved source matrix
formula supplies the generic lower map with diagonal factor one. This is
kept distinct from the determinant-adjusted source word. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Matrix
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceRegularLeviPrimeR8
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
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
local notation "old" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "Y" => unitEmbedding (algebraMap F L) (old).left
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "psiG" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p (old).left b k

theorem source_matrix_equation :
    Y*permutationUnit L (1:Equiv.Perm (Fin n))*
      StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H=
      H*(1:GeneralLinearGroup (Fin n) L)*permutationUnit L v := by
  have he : Y=H*permutationUnit L v*
      (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ :=
    SourceLinearWholeWordRecognitionR8.inner_embedding F L p d n lam hn b k c hc hLang
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  rw [hp,mul_one,he]
  group

section Fiber
variable (w : Fin n→ℤ) (hv : ∀i j,w (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc i)=w (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc j) ↔ w i=w j)

include hv in
def lowerWord : End (specialGroup L (Fin n) w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L (Fin n) p k b 1 v Y H 1
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L).one_mem hv

theorem lowerWord_square : lowerWord F L p d n lam hn hLang b k c hc w hv ≫ inclusion L (Fin n) w H=
    inclusion L (Fin n) w H ≫ psiG :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L (Fin n) p k b 1 v Y H 1
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L).one_mem hv

theorem lowerWord_appTop_injective : Function.Injective
    (lowerWord F L p d n lam hn hLang b k c hc w hv).hom.hom.left.appTop :=
  SpecialLinearLeviPrimeImageR8.lowerWord_appTop_injective L (Fin n) w b v hv 1
    (GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L).one_mem
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang b k c hc) ⟨0,hn⟩
end Fiber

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

theorem mixedPsi_appTop_injective : Function.Injective
    (mixedPsi F L p d n lam hn hLang b k c hc z hgraph).hom.hom.left.appTop :=
  lowerWord_appTop_injective F L p d n lam hn hLang b k c hc WM
    (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)
end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L) (f : ℕ)
variable [Algebra (ZMod p) K]
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "old" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang K hquad e f
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Y" => unitEmbedding e.toRingHom (old).left.val
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "psiG" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e (old).left b k

theorem source_matrix_equation :
    Y*permutationUnit L (1:Equiv.Perm (Fin n))*
      StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H=
      H*(1:GeneralLinearGroup (Fin n) L)*permutationUnit L v := by
  have he : Y=H*permutationUnit L v*
      (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ :=
    SourceUnitaryWholeWordRecognitionR8.inner_embedding F L p d n lam hn b k c hc hLang K hquad e
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  rw [hp,mul_one,he]
  group

section Fiber
variable (w : Fin n→ℤ) (hv : ∀i j,w (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc i)=w (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc j) ↔ w i=w j)

include hv in
def lowerWord : End (specialGroup L (Fin n) w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L (Fin n) p k b 1 v Y H 1
    (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) w
    (GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L).one_mem hv

theorem lowerWord_square : lowerWord F L p d n lam hn hLang K hquad e f b k c hc w hv ≫ inclusion L (Fin n) w H=
    inclusion L (Fin n) w H ≫ psiG :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L (Fin n) p k b 1 v Y H 1
    (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) w
    (GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L).one_mem hv

theorem lowerWord_appTop_injective : Function.Injective
    (lowerWord F L p d n lam hn hLang K hquad e f b k c hc w hv).hom.hom.left.appTop :=
  SpecialLinearLeviPrimeImageR8.lowerWord_appTop_injective L (Fin n) w b v hv 1
    (GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L).one_mem
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) ⟨0,hn⟩
end Fiber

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

theorem mixedPsi_appTop_injective : Function.Injective
    (mixedPsi F L p d n lam hn hLang K hquad e f b k c hc z hgraph).hom.hom.left.appTop :=
  lowerWord_appTop_injective F L p d n lam hn hLang K hquad e f b k c hc WM
    (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)
end Unitary
end Feit.SourceRegularLeviPrimeR8
