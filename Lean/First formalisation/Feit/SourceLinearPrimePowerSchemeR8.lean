import Feit.SourceLinearSpecialRegularDefectsR8
import Feit.SourceLinearPrimeSchemeR8
import Feit.SourceLinearB00StrictSchemeR8
import Feit.StandardLinearPrimePowerKernelR8
import Feit.StandardRegularPrimeFrobeniusR8
import Feit.SourceB00SchemeFrobeniusR8

/-! The actual chosen source field word has a polynomial power equal to full
Frobenius followed by the SAME finite word power acting through B00. Its
ordered matrix defect and genuine strict subgroup scheme action are retained. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearPrimePowerSchemeR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "actG" => StandardLinearRegularMatrixR8.regularGAction F n p
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang

variable (k : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "oldA" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "oldT" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p oldA oldT
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "a" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang false k c1 hc1
local notation "t" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang true 0 c2 hc2
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c2 hc2
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
variable (f : ℕ) (hq : Nat.card F=p^f)
variable (r : ℕ) (hr : r∣f) (hk : k=f/r)

private theorem special_mem (g : Ext) (hg : g∈(MM).map sp) : g∈B00 := by
  rcases hg with ⟨m,hm,rfl⟩
  apply Subgroup.mem_sup_left
  refine ⟨(SpecialLinearGroup.toGL) m,?_,rfl⟩
  rw [SourceLinearRationalWeightSubgroupR6.rationalM_eq_comap F L d n lam hn hLang W] at hm
  exact hm

include hq hr hk in
theorem power_mem : a^r∈B00 := by
  exact special_mem F L p d n lam hn hLang z hgraph c2 hc2 _ (SourceLinearSpecialRegularDefectsR8.field_power F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)

def sigmaElement : B00 := ⟨a^r,power_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk⟩

theorem sigmaElement_val : (sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk).val=a^r := rfl

theorem sigma_action :
    SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 (sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)=
      SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p k r false false (unitEmbedding (algebraMap F L) (a).left) := by
  have hkr : k*r=f := by rw [hk];exact Nat.div_mul_cancel hr
  exact StandardLinearPrimePowerKernelR8.action_powerElement F L n p f hq (a).left false k r hkr

theorem power_eq_F_sigma :
    (End.of (SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1))^r=
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
        (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 (sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)).hom := by
  rw [sigma_action]
  have hkr : k*r=f := by rw [hk];exact Nat.div_mul_cancel hr
  exact SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p k r f hkr false false (unitEmbedding (algebraMap F L) (a).left)

theorem strict_sigma_square :
    SourceLinearB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph ≫
      (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 (sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)).hom=
    (SourceLinearB00StrictSchemeR8.strictAction F L p d n lam hn hLang z hgraph c2 hc2 (sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)).hom ≫
      SourceLinearB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph :=
  SourceLinearB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang z hgraph c2 hc2 (sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)

include hq in
theorem psi_commutes_F :
    SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1 ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1=
    SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
      SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1 :=
  StandardRegularPrimeFrobeniusR8.Linear.commutes_F F L n p f hq (a).left false k

end Feit.SourceLinearPrimePowerSchemeR8
