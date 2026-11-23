import Feit.SourceLeviPrimeSchemeR8
import Feit.SpecialLinearLeviPrimeImageR8

/-! The actual original GL/GU prime word has the SAME whole Levi as its
schematic image. All generic matrix, diagonal and fiber conditions are
discharged by the original selected source word. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviPrimeImageR8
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
open SourceLeviPrimeSchemeR8.Linear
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

section Fiber
variable (w : Fin n→ℤ)
  (hv : ∀i j,w (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc i)=
    w (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc j) ↔ w i=w j)


theorem lowerWord_appTop_injective : Function.Injective
    (lowerWord F L p d n lam hn hLang b k c hc w hv).hom.hom.left.appTop :=
  SpecialLinearLeviPrimeImageR8.lowerWord_appTop_injective L (Fin n) w b v hv D
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w)
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang b k c hc) ⟨0,hn⟩

theorem lowerWord_ker : (lowerWord F L p d n lam hn hLang b k c hc w hv).hom.hom.left.ker=⊥ :=
  SpecialLinearLeviPrimeImageR8.lowerWord_ker L (Fin n) w b v hv D
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w)
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang b k c hc) ⟨0,hn⟩

include hv in
theorem lowerWord_image : ((inclusion L (Fin n) w H ≫ psiG).hom.hom.left).ker=
    (inclusion L (Fin n) w H).hom.hom.left.ker :=
  SpecialLinearLeviPrimeImageR8.inclusion_image L (Fin n) w b v hv D
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w)
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang b k c hc) ⟨0,hn⟩

end Fiber

local notation "WO" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam ∘ (idx).symm


theorem orbitPsi_ker : (orbitPsi F L p d n lam hn hLang b k c hc).hom.hom.left.ker=⊥ :=
  lowerWord_ker F L p d n lam hn hLang b k c hc WO (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

theorem orbit_image : ((inclusion L (Fin n) WO H ≫ psiG).hom.hom.left).ker=
    (inclusion L (Fin n) WO H).hom.hom.left.ker :=
  lowerWord_image F L p d n lam hn hLang b k c hc WO (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "WM" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph ∘ (idx).symm


theorem mixedPsi_ker : (mixedPsi F L p d n lam hn hLang b k c hc z hgraph).hom.hom.left.ker=⊥ :=
  lowerWord_ker F L p d n lam hn hLang b k c hc WM (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

theorem mixed_image : ((inclusion L (Fin n) WM H ≫ psiG).hom.hom.left).ker=
    (inclusion L (Fin n) WM H).hom.hom.left.ker :=
  lowerWord_image F L p d n lam hn hLang b k c hc WM (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

end Linear

namespace Unitary
open SourceLeviPrimeSchemeR8.Unitary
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

section Fiber
variable (w : Fin n→ℤ)
  (hv : ∀i j,w (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc i)=
    w (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc j) ↔ w i=w j)


theorem lowerWord_appTop_injective : Function.Injective
    (lowerWord F L p d n lam hn hLang K hquad e f b k c hc w hv).hom.hom.left.appTop :=
  SpecialLinearLeviPrimeImageR8.lowerWord_appTop_injective L (Fin n) w b v hv D
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w)
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) ⟨0,hn⟩

theorem lowerWord_ker : (lowerWord F L p d n lam hn hLang K hquad e f b k c hc w hv).hom.hom.left.ker=⊥ :=
  SpecialLinearLeviPrimeImageR8.lowerWord_ker L (Fin n) w b v hv D
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w)
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) ⟨0,hn⟩

include hv in
theorem lowerWord_image : ((inclusion L (Fin n) w H ≫ psiG).hom.hom.left).ker=
    (inclusion L (Fin n) w H).hom.hom.left.ker :=
  SpecialLinearLeviPrimeImageR8.inclusion_image L (Fin n) w b v hv D
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w)
    p k 1 Y H (source_matrix_equation F L p d n lam hn hLang K hquad e f b k c hc) ⟨0,hn⟩

end Fiber

local notation "WO" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam ∘ (idx).symm


theorem orbitPsi_ker : (orbitPsi F L p d n lam hn hLang K hquad e f b k c hc).hom.hom.left.ker=⊥ :=
  lowerWord_ker F L p d n lam hn hLang K hquad e f b k c hc WO (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

theorem orbit_image : ((inclusion L (Fin n) WO H ≫ psiG).hom.hom.left).ker=
    (inclusion L (Fin n) WO H).hom.hom.left.ker :=
  lowerWord_image F L p d n lam hn hLang K hquad e f b k c hc WO (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "WM" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph ∘ (idx).symm


theorem mixedPsi_ker : (mixedPsi F L p d n lam hn hLang K hquad e f b k c hc z hgraph).hom.hom.left.ker=⊥ :=
  lowerWord_ker F L p d n lam hn hLang K hquad e f b k c hc WM (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

theorem mixed_image : ((inclusion L (Fin n) WM H ≫ psiG).hom.hom.left).ker=
    (inclusion L (Fin n) WM H).hom.hom.left.ker :=
  lowerWord_image F L p d n lam hn hLang K hquad e f b k c hc WM (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph b k c hc)

end Unitary

end Feit.SourceLeviPrimeImageR8
