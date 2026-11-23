import Feit.SourceMixedVaryingLangR8
import Feit.StandardLinearPrimePowerKernelR8
import Feit.StandardUnitaryPrimePowerKernelR8

/-! The actual original cyclic-kernel action is the literal ordered-norm
and graph automorphism. The SAME selected element and its quotient order
are retained. The GU full-F graph correction is not discarded. -/
noncomputable section
open CategoryTheory Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedPowerSymmetrySigmaR9.Linear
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
/-- Exact source kernel action, with its full ordered norm and graph power. -/
theorem powerSymmetry_eq_sigma (x : BB) (b : Bool) (q N : ℕ)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) q)
    (ho : orderOf (QuotientGroup.mk' H x)=N) (hqN : q*N=f) :
    SourceMixedVaryingLangR8.Linear.powerSymmetry
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x =
      SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p q N b false
        (unitEmbedding (algebraMap F L) x.val.left) := by
  have he : kin (inc (CyclicQuotientActionExtension.powerElement H x)) =
      StandardLinearPrimePowerKernelR8.powerElement F n p f hq x.val.left b q N hqN := by
    apply Subtype.ext
    change x.val ^ orderOf (QuotientGroup.mk' H x) =
      (StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) q)^N
    rw [ho]
    exact congrArg (fun y : StandardLinearRegularExtensionR8.Extension F n p => y^N) hw
  change StandardKernelSchemeActionR8.Linear.action F L n p
    (kin (inc (CyclicQuotientActionExtension.powerElement H x))) = _
  rw [he]
  exact StandardLinearPrimePowerKernelR8.action_powerElement F L n p f hq x.val.left b q N hqN
end Feit.SourceMixedPowerSymmetrySigmaR9.Linear

namespace Feit.SourceMixedPowerSymmetrySigmaR9.Unitary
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

/-- The GU full-F graph correction remains inside the actual source action. -/
theorem powerSymmetry_eq_sigma (x : BB) (b : Bool) (q N : ℕ)
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) q)
    (ho : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
      orderOf (QuotientGroup.mk' H x)=N) (hqN : q*N=f) :
    SourceMixedVaryingLangR8.Unitary.powerSymmetry
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x =
      SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p q N b true
        (unitEmbedding e.toRingHom x.val.left.val) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  have he : kin (inc (CyclicQuotientActionExtension.powerElement H x)) =
      StandardUnitaryPrimePowerKernelR8.powerElement F K hquad n p f hq x.val.left b q N hqN := by
    apply Subtype.ext
    change x.val ^ orderOf (QuotientGroup.mk' H x) =
      (StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) q)^N
    rw [ho]
    exact congrArg (fun y : StandardUnitaryRegularExtensionR8.Extension F K hquad n p => y^N) hw
  change StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom
    (kin (inc (CyclicQuotientActionExtension.powerElement H x))) = _
  rw [he]
  exact StandardUnitaryPrimePowerKernelR8.action_powerElement F K L hquad n p e f hq x.val.left b q N hqN
end Feit.SourceMixedPowerSymmetrySigmaR9.Unitary
