import Feit.SourceB00SchemeActionR8
import Feit.StandardKernelSchemeFrobeniusR8

/-! Every element of the SAME source B00 commutes with the original
polynomial Frobenius as a morphism of the actual SL group scheme.
The finite left matrix and actual graph coordinate are unchanged. -/
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceB00SchemeFrobeniusR8.Linear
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


variable (f : ℕ) (hq : Nat.card F=p^f)
include hq in
theorem commutes_F (b : B00) :
    (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang w c hc b).hom ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
      (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang w c hc b).hom :=
  StandardKernelSchemeFrobeniusR8.Linear.commutes_F F L n p f hq
    (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang w c hc b)

end Feit.SourceB00SchemeFrobeniusR8.Linear

namespace Feit.SourceB00SchemeFrobeniusR8.Unitary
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


theorem commutes_F (b : B00) :
    (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f w c hc hq b).hom ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
      (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f w c hc hq b).hom :=
  StandardKernelSchemeFrobeniusR8.Unitary.commutes_F F K L hquad n p f hq e
    (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq b)

end Feit.SourceB00SchemeFrobeniusR8.Unitary
