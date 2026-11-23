import Feit.SpecialLinearSkewProductImageR8
import Feit.SourcePrimeSkewSchemeR8

/-! Original GL/GU first-image action. The actual original B00
sigma preserves U0 and commutes with the chosen prime word by proved
source endpoints. The first-image automorphism and inverse-head square
are then derived from full scheme kernels, not from rational points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourcePrimeFirstImageR8.Linear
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
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "Y" => unitEmbedding (algebraMap F L) (a).left
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "ss" => SourceLinearPrimePowerSchemeR8.sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk
local notation "sigma" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 ss
local notation "sigma0" => SourceLinearB00StrictSchemeR8.strictAction F L p d n lam hn hLang z hgraph c2 hc2 ss

abbrev firstImageGroup := SpecialLinearSkewStrictFamilyR8.group L (Fin n) WF false 1 1

def firstImageInclusion : firstImageGroup F L d n lam z hgraph ⟶ G :=
  SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k false 1 Y H 1

def firstImageAutomorphism : Aut (firstImageGroup F L d n lam z hgraph) :=
  SpecialLinearSkewProductImageR8.firstImageAutomorphism L (Fin n) p WF k false 1 Y H sigma sigma0
    (SourceLinearPrimePowerSchemeR8.strict_sigma_square F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)
    (SourcePrimeSkewSchemeR8.Linear.psi_sigma_commutes F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk).symm

theorem head_square :
    SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k false 1 Y H 1 ≫ (sigma).inv=
      (firstImageAutomorphism F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk).inv ≫ SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k false 1 Y H 1 :=
  SpecialLinearSkewProductImageR8.head_square L (Fin n) p WF k false 1 Y H sigma sigma0
    (SourceLinearPrimePowerSchemeR8.strict_sigma_square F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk)
    (SourcePrimeSkewSchemeR8.Linear.psi_sigma_commutes F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk).symm

end Feit.SourcePrimeFirstImageR8.Linear

namespace Feit.SourcePrimeFirstImageR8.Unitary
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
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "Y" => unitEmbedding e.toRingHom (a).left.val
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "ss" => SourceUnitaryPrimePowerSchemeR8.sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk
local notation "sigma" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq ss
local notation "sigma0" => SourceUnitaryB00StrictSchemeR8.strictAction F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 ss

abbrev firstImageGroup := SpecialLinearSkewStrictFamilyR8.group L (Fin n) WF false 1 1

def firstImageInclusion : firstImageGroup F L d n lam z hgraph ⟶ G :=
  SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k false 1 Y H 1

def firstImageAutomorphism : Aut (firstImageGroup F L d n lam z hgraph) :=
  SpecialLinearSkewProductImageR8.firstImageAutomorphism L (Fin n) p WF k false 1 Y H sigma sigma0
    (SourceUnitaryPrimePowerSchemeR8.strict_sigma_square F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)
    (SourcePrimeSkewSchemeR8.Unitary.psi_sigma_commutes F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk).symm

theorem head_square :
    SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k false 1 Y H 1 ≫ (sigma).inv=
      (firstImageAutomorphism F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk).inv ≫ SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k false 1 Y H 1 :=
  SpecialLinearSkewProductImageR8.head_square L (Fin n) p WF k false 1 Y H sigma sigma0
    (SourceUnitaryPrimePowerSchemeR8.strict_sigma_square F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk)
    (SourcePrimeSkewSchemeR8.Unitary.psi_sigma_commutes F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk).symm

end Feit.SourcePrimeFirstImageR8.Unitary
