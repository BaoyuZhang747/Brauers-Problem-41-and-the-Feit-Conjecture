import Feit.SourceLinearB00AlgebraicActionR8
import Feit.SourceUnitaryB00AlgebraicActionR8
import Feit.StandardKernelSchemeActionR8
import Feit.SpecialLinearInnerGraphSchemePointsR8

/-! The SAME source B00 acts on the actual SL group scheme over L.
The entire left matrix is retained in a formula over every commutative
L-algebra. The finite graph coordinate alone is lifted; no finite Galois
action on the algebraic closure is postulated. -/
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceB00SchemeActionR8.Linear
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

open FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (w : Index L (scalarFrobenius F L) d n lam→ℤ)
  (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "t" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang true 0 c hc
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p

local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang w c hc
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)

def action : B00→*CategoryTheory.Aut G :=
  (StandardKernelSchemeActionR8.Linear.action F L n p).comp
    (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang w c hc)

theorem action_element (b : B00) : action F L p d n lam hn hLang w c hc b=
    SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding (algebraMap F L) b.val.left)*
      SpecialLinearInnerGraphSchemeR8.graphHom L (Fin n) (b.val.right.1) := rfl

theorem matrix_point (b : B00) (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A
      (x ≫ (action F L p d n lam hn hLang w c hc b).hom.hom.hom))=
    GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (unitEmbedding (algebraMap F L) b.val.left) A*
      (if b.val.right.1=1 then SpecialLinearGroup.toGL
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A x)
       else GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) A (SpecialLinearGroup.toGL
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A x)))*
      (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (unitEmbedding (algebraMap F L) b.val.left) A)⁻¹ :=
  SpecialLinearInnerGraphSchemePointsR8.action_point_toGL L (Fin n) (unitEmbedding (algebraMap F L) b.val.left) (b.val.right.1) A x

end Feit.SourceB00SchemeActionR8.Linear

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceB00SchemeActionR8.Unitary
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable [Algebra (ZMod p) K] (f : ℕ)
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e

open FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (w : Index L (inverseFrobenius F L) d n lam→ℤ)
  (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "t" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f true 0 c hc
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p

variable (hq : Nat.card F=p^f)

local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f w c hc
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)

def action : B00→*CategoryTheory.Aut G :=
  (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom).comp
    (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq)

theorem action_element (b : B00) : action F L p d n lam hn hLang K hquad e f w c hc hq b=
    SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding e.toRingHom b.val.left.val)*
      SpecialLinearInnerGraphSchemeR8.graphHom L (Fin n) (StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq b)) := rfl

theorem matrix_point (b : B00) (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A
      (x ≫ (action F L p d n lam hn hLang K hquad e f w c hc hq b).hom.hom.hom))=
    GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (unitEmbedding e.toRingHom b.val.left.val) A*
      (if StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq b)=1 then SpecialLinearGroup.toGL
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A x)
       else GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) A (SpecialLinearGroup.toGL
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv L (Fin n) A x)))*
      (GeneralLinearInnerSchemeR7.baseMatrix L (Fin n) (unitEmbedding e.toRingHom b.val.left.val) A)⁻¹ :=
  SpecialLinearInnerGraphSchemePointsR8.action_point_toGL L (Fin n) (unitEmbedding e.toRingHom b.val.left.val) (StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq b)) A x

end Feit.SourceB00SchemeActionR8.Unitary

