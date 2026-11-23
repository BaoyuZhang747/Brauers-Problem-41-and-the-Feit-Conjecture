import Feit.SourceMixedPowerSymmetrySigmaR9
import Feit.TypeAPrimeGraphWrapSchemeR10

/-! The corrected closing scheme arrow uses the literal SAME selected
source element, quotient order and KH power action. Both linear and unitary
graph defects are retained; no inverse coefficient Frobenius is used. -/
noncomputable section
open CategoryTheory Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedCorrectedWrapR10.Linear
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelWeightedSupportR6
open FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
variable (k : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
variable (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "a" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "t" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t
local notation "H" => (SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB
local notation "inc" => SourceMixedQuotientSchemeR8.Linear.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "kin" => SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2
variable (f : ℕ) (hq : Nat.card F=p^f)

include hq in
/-- The closing arrow is the original word followed by the inverse SAME kernel action. -/
theorem wrap_morphism (x : BB) (b : Bool) (q N : ℕ)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) q)
    (ho : orderOf (QuotientGroup.mk' H x)=N) (hqN : q*N=f) :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q
      (TypeAPrimeGraphWrapChartsR9.wrapGraph N b false) 1
      (TypeAPrimeGraphWrapChartsR9.wrapInner (Fin n) L p q N b false (unitEmbedding (algebraMap F L) x.val.left))=
    SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q b 1 (unitEmbedding (algebraMap F L) x.val.left) ≫
      (SourceMixedVaryingLangR8.Linear.powerSymmetry
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x).inv := by
  rw [SourceMixedPowerSymmetrySigmaR9.Linear.powerSymmetry_eq_sigma
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b q N hw ho hqN]
  exact TypeAPrimeGraphWrapSchemeR10.wrap_morphism L (Fin n) p q N b false (unitEmbedding (algebraMap F L) x.val.left)
end Feit.SourceMixedCorrectedWrapR10.Linear

namespace Feit.SourceMixedCorrectedWrapR10.Unitary
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K] (f : ℕ) (hq : Nat.card F=p^f)
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
variable (k : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
variable (chi : Irr (standardSU F K hquad n))
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t
local notation "H" => (SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB
local notation "inc" => SourceMixedQuotientSchemeR8.Unitary.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "kin" => SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq

/-- The closing arrow is the original word followed by the inverse SAME kernel action. -/
theorem wrap_morphism (x : BB) (b : Bool) (q N : ℕ)
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) q)
    (ho : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
      orderOf (QuotientGroup.mk' H x)=N) (hqN : q*N=f) :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q
      (TypeAPrimeGraphWrapChartsR9.wrapGraph N b true) 1
      (TypeAPrimeGraphWrapChartsR9.wrapInner (Fin n) L p q N b true (unitEmbedding e.toRingHom x.val.left.val))=
    SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q b 1 (unitEmbedding e.toRingHom x.val.left.val) ≫
      (SourceMixedVaryingLangR8.Unitary.powerSymmetry
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
      (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x).inv := by
  rw [SourceMixedPowerSymmetrySigmaR9.Unitary.powerSymmetry_eq_sigma
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
      (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b q N hw ho hqN]
  exact TypeAPrimeGraphWrapSchemeR10.wrap_morphism L (Fin n) p q N b true (unitEmbedding e.toRingHom x.val.left.val)
end Feit.SourceMixedCorrectedWrapR10.Unitary
