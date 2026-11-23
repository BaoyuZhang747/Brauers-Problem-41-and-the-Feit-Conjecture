import Feit.SourceUnitarySpecialRegularWordR8
import Feit.SourceUnitaryRegularCharacterCoverR8
import Feit.StandardKernelAlgebraicPropertiesR8

/-! Literal algebraic matrix action of the SAME source B00, using the
chosen special-left graph word. Regular elements, scalars, Frobenius and
the original finite action are retained by exact squares. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryB00AlgebraicActionR8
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

def subgroup : Subgroup Ext := (LL).map reg⊔Subgroup.zpowers t

def regularElement : LL→*subgroup F L p d n lam hn hLang K hquad e f w c hc where
  toFun l := ⟨reg l.val,Subgroup.mem_sup_left ⟨l.val,l.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one reg)
  map_mul' x y := Subtype.ext (map_mul reg x.val y.val)

def graphElement : subgroup F L p d n lam hn hLang K hquad e f w c hc :=
  ⟨t,Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩

variable (hq : Nat.card F=p^f)
include hq in
theorem subgroup_le_kernel : subgroup F L p d n lam hn hLang K hquad e f w c hc≤StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f := by
  apply sup_le
  · rintro _ ⟨g,hg,rfl⟩
    change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
    exact map_one _
  · apply Subgroup.zpowers_le.mpr
    change UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f t=1
    change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f
      ((UnitaryPreferredFieldQuotientR8.prime F K hquad p^f)^1*
        UnitaryPreferredFieldQuotientR8.prime F K hquad p^0)=1
    rw [pow_one,pow_zero,mul_one]
    exact UnitaryPreferredFieldQuotientR8.quotient_graph F K hquad p f

def kernelInclusion : subgroup F L p d n lam hn hLang K hquad e f w c hc→*StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f :=
  Subgroup.inclusion (subgroup_le_kernel F L p d n lam hn hLang K hquad e f w c hc hq)

def action : subgroup F L p d n lam hn hLang K hquad e f w c hc→*MulAut (GeneralLinearGroup (Fin n) L) :=
  (StandardUnitaryKernelAlgebraicActionR8.action F K L hquad n p f hq e.toRingHom).comp (kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq)

theorem inclusion_square (b : subgroup F L p d n lam hn hLang K hquad e f w c hc) (g : standardGU F K hquad n) :
    action F L p d n lam hn hLang K hquad e f w c hc hq b (unitEmbedding e.toRingHom g.val)=
      unitEmbedding e.toRingHom (StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p b.val g).val :=
  StandardUnitaryKernelAlgebraicActionR8.inclusion_square F K L hquad n p f hq e.toRingHom (kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq b) g

theorem regular_action (l : LL) :
    action F L p d n lam hn hLang K hquad e f w c hc hq (regularElement F L p d n lam hn hLang K hquad e f w c hc l)=MulAut.conj (unitEmbedding e.toRingHom l.val.val) :=
  StandardUnitaryKernelAlgebraicActionR8.action_regular F K L hquad n p f hq e.toRingHom l.val

theorem commutes_F (b : subgroup F L p d n lam hn hLang K hquad e f w c hc) :
    Commute (action F L p d n lam hn hLang K hquad e f w c hc hq b) (StandardUnitaryFixedPointsR6.standardF F L n) :=
  StandardKernelAlgebraicPropertiesR8.Unitary.commutes_F F K L hquad n p f hq e
    (kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq b)

def scalarElement (z : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad) : subgroup F L p d n lam hn hLang K hquad e f w c hc :=
  regularElement F L p d n lam hn hLang K hquad e f w c hc
    ⟨RegularScalarKernelR8.Unitary.scalar F K hquad n z,
      SourceUnitaryRationalSupplementR7.scalar_mem F L d n lam hn hLang K hquad e w z.val _ rfl⟩

theorem scalar_action (z : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad) :
    action F L p d n lam hn hLang K hquad e f w c hc hq (scalarElement F L p d n lam hn hLang K hquad e f w c hc z)=1 :=
  StandardKernelAlgebraicPropertiesR8.Unitary.scalar_trivial F K L hquad n p f hq e z

end Feit.SourceUnitaryB00AlgebraicActionR8
