import Feit.SourceLinearSpecialRegularWordR8
import Feit.SourceLinearRegularCharacterCoverR8
import Feit.StandardKernelAlgebraicPropertiesR8

/-! Literal algebraic matrix action of the SAME source B00, using the
chosen special-left graph word. Regular elements, scalars, Frobenius and
the original finite action are retained by exact squares. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearB00AlgebraicActionR8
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

def subgroup : Subgroup Ext := (LL).map reg⊔Subgroup.zpowers t

def regularElement : LL→*subgroup F L p d n lam hn hLang w c hc where
  toFun l := ⟨reg l.val,Subgroup.mem_sup_left ⟨l.val,l.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one reg)
  map_mul' x y := Subtype.ext (map_mul reg x.val y.val)

def graphElement : subgroup F L p d n lam hn hLang w c hc :=
  ⟨t,Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩
theorem subgroup_le_kernel : subgroup F L p d n lam hn hLang w c hc≤StandardLinearKernelAlgebraicActionR8.kernel F n p := by
  apply sup_le
  · rintro _ ⟨g,hg,rfl⟩
    rfl
  · apply Subgroup.zpowers_le.mpr
    change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^0=1
    exact pow_zero _

def kernelInclusion : subgroup F L p d n lam hn hLang w c hc→*StandardLinearKernelAlgebraicActionR8.kernel F n p :=
  Subgroup.inclusion (subgroup_le_kernel F L p d n lam hn hLang w c hc)

def action : subgroup F L p d n lam hn hLang w c hc→*MulAut (GeneralLinearGroup (Fin n) L) :=
  (StandardLinearKernelAlgebraicActionR8.action F L n p).comp (kernelInclusion F L p d n lam hn hLang w c hc)

theorem inclusion_square (b : subgroup F L p d n lam hn hLang w c hc) (g : GeneralLinearGroup (Fin n) F) :
    action F L p d n lam hn hLang w c hc b (unitEmbedding (algebraMap F L) g)=
      unitEmbedding (algebraMap F L) (StandardLinearRegularMatrixR8.regularGAction F n p b.val g) :=
  StandardLinearKernelAlgebraicActionR8.inclusion_square F L n p (kernelInclusion F L p d n lam hn hLang w c hc b) g

theorem regular_action (l : LL) :
    action F L p d n lam hn hLang w c hc (regularElement F L p d n lam hn hLang w c hc l)=MulAut.conj (unitEmbedding (algebraMap F L) l.val) :=
  StandardLinearKernelAlgebraicActionR8.action_regular F L n p l.val

theorem commutes_F (b : subgroup F L p d n lam hn hLang w c hc) :
    Commute (action F L p d n lam hn hLang w c hc b) (FiniteClassicalLangStatementR6.linearFrobenius F L n) :=
  StandardKernelAlgebraicPropertiesR8.Linear.commutes_F F L n p
    (kernelInclusion F L p d n lam hn hLang w c hc b)

def scalarElement (z : Fˣ) : subgroup F L p d n lam hn hLang w c hc :=
  regularElement F L p d n lam hn hLang w c hc
    ⟨GeneralLinearGroup.scalar (Fin n) z,SourceLinearRationalSupplementR7.scalar_mem F L d n lam hn hLang w z⟩

theorem scalar_action (z : Fˣ) : action F L p d n lam hn hLang w c hc (scalarElement F L p d n lam hn hLang w c hc z)=1 :=
  StandardKernelAlgebraicPropertiesR8.Linear.scalar_trivial F L n p z

end Feit.SourceLinearB00AlgebraicActionR8
