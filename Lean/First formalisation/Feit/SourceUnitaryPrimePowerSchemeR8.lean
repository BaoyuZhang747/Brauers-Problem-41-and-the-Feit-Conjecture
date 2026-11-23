import Feit.SourceUnitarySpecialRegularDefectsR8
import Feit.SourceUnitaryPrimeSchemeR8
import Feit.SourceUnitaryB00StrictSchemeR8
import Feit.StandardUnitaryPrimePowerKernelR8
import Feit.StandardRegularPrimeFrobeniusR8
import Feit.SourceB00SchemeFrobeniusR8

/-! The actual chosen source field word has a polynomial power equal to full
Frobenius followed by the SAME finite word power acting through B00. Its
ordered matrix defect and genuine strict subgroup scheme action are retained. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryPrimePowerSchemeR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "actG" => StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e

variable (k : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "oldA" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "oldT" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p oldA oldT
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "a" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f false k c1 hc1
local notation "t" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f true 0 c2 hc2
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c2 hc2
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
variable (r : ℕ) (hr : r∣f) (hk : k=f/r)

private theorem special_mem (g : Ext) (hg : g∈(MM).map sp) : g∈B00 := by
  rcases hg with ⟨m,hm,rfl⟩
  apply Subgroup.mem_sup_left
  refine ⟨(CenteredStandardSpecialUnitaryR3.toGU F K hquad n) m,?_,rfl⟩
  rw [SourceUnitaryRationalSubgroupR6.rationalM_eq_comap F L d n lam hn hLang K hquad e W] at hm
  exact hm

include hq hr hk in
theorem power_mem : a^r∈B00 := by
  have hm : a^r*t⁻¹∈B00 := special_mem F L p d n lam hn hLang K hquad e f z hgraph c2 hc2 _ (SourceUnitarySpecialRegularDefectsR8.field_power F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)
  have ht : t∈B00 := Subgroup.mem_sup_right (Subgroup.mem_zpowers t)
  simpa only [inv_mul_cancel_right] using (B00).mul_mem hm ht

def sigmaElement : B00 := ⟨a^r,power_mem F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk⟩

theorem sigmaElement_val : (sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk).val=a^r := rfl

theorem sigma_action :
    SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq (sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)=
      SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p k r false true (unitEmbedding e.toRingHom (a).left.val) := by
  have hkr : k*r=f := by rw [hk];exact Nat.div_mul_cancel hr
  exact StandardUnitaryPrimePowerKernelR8.action_powerElement F K L hquad n p e f hq (a).left false k r hkr

theorem power_eq_F_sigma :
    (End.of (SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1))^r=
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
        (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq (sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)).hom := by
  rw [sigma_action]
  have hkr : k*r=f := by rw [hk];exact Nat.div_mul_cancel hr
  exact SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p k r f hkr false true (unitEmbedding e.toRingHom (a).left.val)

theorem strict_sigma_square :
    SourceUnitaryB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph ≫
      (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq (sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)).hom=
    (SourceUnitaryB00StrictSchemeR8.strictAction F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 (sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)).hom ≫
      SourceUnitaryB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph :=
  SourceUnitaryB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 (sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)

include hq in
theorem psi_commutes_F :
    SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1 ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
      SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1 :=
  StandardRegularPrimeFrobeniusR8.Unitary.commutes_F F K L hquad n p f hq e (a).left false k

end Feit.SourceUnitaryPrimePowerSchemeR8
