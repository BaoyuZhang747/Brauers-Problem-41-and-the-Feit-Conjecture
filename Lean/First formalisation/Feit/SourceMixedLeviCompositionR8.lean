import Feit.SourceRegularLeviPrimeR8
import Feit.StandardRegularMixedSchemeR8
import Feit.SourceLinearB00LeviSchemeR8
import Feit.SourceUnitaryB00LeviSchemeR8
import Feit.SourcePrimeSkewSchemeR8
import Feit.SourceLeviIteratedPrimeImageR8

/-! The literal mixed word reg(l)*oldT^b*oldA^m has a genuine lower
Levi map with full schematic image. The original, unadjusted coefficient
word and the actual B00 kernel element are composed on every test algebra.
No equality of scheme maps is inferred from finite points. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Matrix
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceMixedLeviCompositionR8
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open FiniteFieldFixedMatricesR3
open SpecialLinearCentralizerSchemeR6 SpecialLinearConjugateAmbientSchemeR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

private theorem composite_square {D : Type*} [Category D] {M G : D}
    (i : M ⟶ G) (a : End M) (q : End G) (u : End M) (v P : End G)
    (ha : a ≫ i=i ≫ q) (hu : i ≫ v=u ≫ i) (hq : q ≫ v=P) :
    (a ≫ u) ≫ i=i ≫ P := by
  rw [Category.assoc,←hu,←Category.assoc,ha,Category.assoc,hq]

local instance ambientAffine (n : ℕ) : IsAffine (specialGroup L (Fin n) (fun _=>0)).X.left := by
  change IsAffine (Spec (CommRingCat.of (SpecialLinearCentralizerCoordinateR6.SpecialRing L (Fin n) (fun _=>0))))
  infer_instance

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (k : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (idx).symm
local notation "C" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "oldA" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "oldT" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c2 hc2
local notation "KA" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2
local notation "MA" => SourceLinearB00LeviSchemeR8.leviAction F L p d n lam hn hLang z hgraph c2 hc2
local notation "kernelMap" => SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2
local notation "M" => specialGroup L (Fin n) WF
local notation "G" => specialGroup L (Fin n) (fun _=>0)
local notation "inc" => inclusion L (Fin n) WF C
local notation "aM" => SourceRegularLeviPrimeR8.Linear.mixedPsi F L p d n lam hn hLang false k c1 hc1 z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p

/-- The actual old graph factor belongs to the same B00 after the proved
old/special generator correction. -/
def kernelElement (l : LL) (b : Bool) : B00 :=
  ⟨reg l.val*(oldT)^(if b then 1 else 0),by
    rw [SourcePrimeSkewSchemeR8.Linear.subgroup_eq_old F L p d n lam hn hLang z hgraph c2 hc2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨l.val,l.property,rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))⟩

local notation "zB" => kernelElement F L p d n lam hn hLang z hgraph c2 hc2

theorem kernel_graph (l : LL) (b : Bool) :
    (kernelMap (zB l b)).val.right.1=(Multiplicative.ofAdd (1:ZMod 2))^(if b then 1 else 0) := by
  change ((StandardLinearRegularPreferredR8.right F n p)
    (reg l.val*(oldT)^(if b then 1 else 0))).1=_
  rw [map_mul,map_pow,StandardLinearRegularPreferredR8.right_regular,
    SourceLinearRegularSourceWordR8.sourceWord,StandardLinearRegularPreferredR8.right_word,one_mul]
  rfl

/-- The literal full left matrix of the finite mixed word. -/
def mixedWord (l : LL) (b : Bool) (m : ℕ) :=
  reg l.val*(oldT)^(if b then 1 else 0)*(oldA)^m

def lowerMixed (l : LL) (b : Bool) (m : ℕ) : End M :=
  (aM^m : End M) ≫ (MA (zB l b)).hom

theorem upper_composition (l : LL) (b : Bool) (m : ℕ) :
    ((End.of (psiOf (oldA).left false k))^m) ≫ (KA (zB l b)).hom=
      psiOf (mixedWord F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m) := by
  exact StandardRegularMixedSchemeR8.Linear.coefficient_power_kernel
    F L n p (oldA).left k m (kernelMap (zB l b)) b
      (kernel_graph F L p d n lam hn hLang z hgraph c2 hc2 l b)

theorem lowerMixed_square (l : LL) (b : Bool) (m : ℕ) :
    lowerMixed F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m ≫ inc=
      inc ≫ psiOf (mixedWord F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m) := by
  have hp := SourceLeviIteratedPrimeImageR8.General.power_square M G inc aM
    (End.of (psiOf (oldA).left false k))
    (SourceRegularLeviPrimeR8.Linear.mixedPsi_square F L p d n lam hn hLang false k c1 hc1 z hgraph) m
  have hs := SourceLinearB00LeviSchemeR8.leviAction_square F L p d n lam hn hLang z hgraph c2 hc2 (zB l b)
  change inc ≫ (KA (zB l b)).hom=(MA (zB l b)).hom ≫ inc at hs
  change ((aM^m : End M) ≫ (MA (zB l b)).hom) ≫ inc=_
  exact composite_square inc (aM^m) ((End.of (psiOf (oldA).left false k))^m)
    (MA (zB l b)).hom (KA (zB l b)).hom
    (psiOf (mixedWord F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m)) hp hs
    (upper_composition F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m)

theorem lowerMixed_appTop_injective (l : LL) (b : Bool) (m : ℕ) :
    Function.Injective (lowerMixed F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m).hom.hom.left.appTop := by
  have hp := SourceLeviIteratedPrimeImageR8.General.power_appTop_injective M aM
    (SourceRegularLeviPrimeR8.Linear.mixedPsi_appTop_injective F L p d n lam hn hLang false k c1 hc1 z hgraph) m
  change Function.Injective (((aM^m : End M).hom.hom.left ≫ (MA (zB l b)).hom.hom.hom.left).appTop)
  exact hp.comp (ConcreteCategory.bijective_of_isIso (MA (zB l b)).hom.hom.hom.left.appTop).1

theorem mixed_image (l : LL) (b : Bool) (m : ℕ) :
    (inc ≫ psiOf (mixedWord F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m)).hom.hom.left.ker=
      (inc).hom.hom.left.ker := by
  rw [←lowerMixed_square F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (lowerMixed_appTop_injective F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m)
end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  [Algebra (ZMod p) K] (f : ℕ) (hq : Nat.card F=p^f)
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (k : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (idx).symm
local notation "C" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "oldA" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "oldT" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c2 hc2
local notation "KA" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq
local notation "MA" => SourceUnitaryB00LeviSchemeR8.leviAction F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2
local notation "kernelMap" => SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq
local notation "M" => specialGroup L (Fin n) WF
local notation "G" => specialGroup L (Fin n) (fun _=>0)
local notation "inc" => inclusion L (Fin n) WF C
local notation "aM" => SourceRegularLeviPrimeR8.Unitary.mixedPsi F L p d n lam hn hLang K hquad e f false k c1 hc1 z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e

/-- The actual old graph factor belongs to the same B00 after the proved
old/special generator correction. -/
def kernelElement (l : LL) (b : Bool) : B00 :=
  ⟨reg l.val*(oldT)^(if b then 1 else 0),by
    rw [SourcePrimeSkewSchemeR8.Unitary.subgroup_eq_old F L p d n lam hn hLang K hquad e f z hgraph c2 hc2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨l.val,l.property,rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))⟩

local notation "zB" => kernelElement F L p d n lam hn hLang K hquad e f z hgraph c2 hc2

theorem kernel_graph (l : LL) (b : Bool) :
    StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq (kernelMap (zB l b))=
      (Multiplicative.ofAdd (1:ZMod 2))^(if b then 1 else 0) := by
  have hr : (kernelMap (zB l b)).val.right=
      (UnitaryPreferredFieldQuotientR8.prime F K hquad p^f)^(if b then 1 else 0) := by
    change UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
      (reg l.val*(oldT)^(if b then 1 else 0))=_
    rw [map_mul,map_pow]
    change 1*(UnitaryRegularRightArithmeticR8.rightHom F K hquad n p oldT)^(if b then 1 else 0)=_
    rw [SourceUnitaryRegularSourceWordR8.sourceWord,UnitaryRegularRightArithmeticR8.word_right]
    simp only [if_true,pow_zero,pow_one,one_mul,mul_one]
  rw [StandardKernelSchemeActionR8.Unitary.sign_apply,hr]
  have hne : UnitaryPreferredFieldQuotientR8.prime F K hquad p^f≠1 := by
    intro he
    have hh := UnitaryPreferredFieldQuotientR8.graph_order F K hquad p f hq
    rw [he,orderOf_one] at hh
    omega
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,pow_zero,pow_one,ite_true,hne]

/-- The literal full left matrix of the finite mixed word. -/
def mixedWord (l : LL) (b : Bool) (m : ℕ) :=
  reg l.val*(oldT)^(if b then 1 else 0)*(oldA)^m

def lowerMixed (l : LL) (b : Bool) (m : ℕ) : End M :=
  (aM^m : End M) ≫ (MA (zB l b)).hom

theorem upper_composition (l : LL) (b : Bool) (m : ℕ) :
    ((End.of (psiOf (oldA).left false k))^m) ≫ (KA (zB l b)).hom=
      psiOf (mixedWord F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m) := by
  exact StandardRegularMixedSchemeR8.Unitary.coefficient_power_kernel
    F K L hquad n p e f hq (oldA).left k m (kernelMap (zB l b)) b
      (kernel_graph F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 l b)

theorem lowerMixed_square (l : LL) (b : Bool) (m : ℕ) :
    lowerMixed F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m ≫ inc=
      inc ≫ psiOf (mixedWord F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m) := by
  have hp := SourceLeviIteratedPrimeImageR8.General.power_square M G inc aM
    (End.of (psiOf (oldA).left false k))
    (SourceRegularLeviPrimeR8.Unitary.mixedPsi_square F L p d n lam hn hLang K hquad e f false k c1 hc1 z hgraph) m
  have hs := SourceUnitaryB00LeviSchemeR8.leviAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 (zB l b)
  change inc ≫ (KA (zB l b)).hom=(MA (zB l b)).hom ≫ inc at hs
  change ((aM^m : End M) ≫ (MA (zB l b)).hom) ≫ inc=_
  exact composite_square inc (aM^m) ((End.of (psiOf (oldA).left false k))^m)
    (MA (zB l b)).hom (KA (zB l b)).hom
    (psiOf (mixedWord F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m)) hp hs
    (upper_composition F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m)

theorem lowerMixed_appTop_injective (l : LL) (b : Bool) (m : ℕ) :
    Function.Injective (lowerMixed F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m).hom.hom.left.appTop := by
  have hp := SourceLeviIteratedPrimeImageR8.General.power_appTop_injective M aM
    (SourceRegularLeviPrimeR8.Unitary.mixedPsi_appTop_injective F L p d n lam hn hLang K hquad e f false k c1 hc1 z hgraph) m
  change Function.Injective (((aM^m : End M).hom.hom.left ≫ (MA (zB l b)).hom.hom.hom.left).appTop)
  exact hp.comp (ConcreteCategory.bijective_of_isIso (MA (zB l b)).hom.hom.hom.left.appTop).1

include hq in
theorem mixed_image (l : LL) (b : Bool) (m : ℕ) :
    (inc ≫ psiOf (mixedWord F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 l b m).left b (k*m)).hom.hom.left.ker=
      (inc).hom.hom.left.ker := by
  rw [←lowerMixed_square F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (lowerMixed_appTop_injective F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m)
end Unitary
end Feit.SourceMixedLeviCompositionR8
