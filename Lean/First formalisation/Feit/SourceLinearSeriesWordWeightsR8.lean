import Feit.SourceLinearAmbientSeriesConjugacyR8
import Feit.SourceLinearSimultaneousWordWeightsR8
import Feit.ClassicalAmbientRawProjectiveR8

/-! An arbitrary original character in the SAME upper rational series yields
whole-word affine multiplicity invariance from its actual compensated word
fixedness. The one simultaneous parameter is retained. No Green character,
U/E2 association, initial multiplicity identity or conjugacy is a premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSeriesWordWeightsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open FiniteFieldFixedMatricesR3 VirtualFiberProduct
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)

section Orbit
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang

include hclosed hp hchar hEquivariance hPartition hAmbient in
theorem orbit_weights (b : Bool) (k : ℕ) (tau : F≃+*F)
    (htau : ∀x,iterateFrobeniusEquiv L p k (algebraMap F L x)=algebraMap F L (tau x))
    (g : GeneralLinearGroup (Fin n) F) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n b tau) chi=chi) :
    ∃c : fixedTorus (scalarFrobenius F L) 1,
      ∀x,weight L (scalarFrobenius F L) d n lam
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
          weight L (scalarFrobenius F L) d n lam x := by
  obtain ⟨x,hx⟩ := SourceLinearAmbientSeriesConjugacyR8.parameter_conjugate
    F L d n lam hn hLang W hW p psi U hEquivariance hPartition hAmbient
    b k tau htau (lowerToUpperDual (F:=F) (L:=L) D s)
    (SourceLinearOrbitSimultaneousDualR7.lower_semisimple F L p d n lam hn) g chi hchi hfix
  have he := ClassicalAmbientRawProjectiveR8.inverse_conjugacy_val F L p D b
    (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k)
    (lowerToUpperDual (F:=F) (L:=L) D s) x hx
  exact SourceLinearSimultaneousWordWeightsR8.orbit_weights F L p d n lam hn
    b (iterateFrobeniusEquiv L p k) x.val x.property he

end Orbit

section Mixed
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang

include hclosed hp hchar hEquivariance hPartition hAmbient in
theorem mixed_weights (b : Bool) (k : ℕ) (tau : F≃+*F)
    (htau : ∀x,iterateFrobeniusEquiv L p k (algebraMap F L x)=algebraMap F L (tau x))
    (g : GeneralLinearGroup (Fin n) F) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n b tau) chi=chi) :
    ∃c : fixedTorus (scalarFrobenius F L) 1,
      ∀x,weight L (scalarFrobenius F L) d n lam
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
          weight L (scalarFrobenius F L) d n lam x := by
  obtain ⟨x,hx⟩ := SourceLinearAmbientSeriesConjugacyR8.parameter_conjugate
    F L d n lam hn hLang W hW p psi U hEquivariance hPartition hAmbient
    b k tau htau (lowerToUpperDual (F:=F) (L:=L) D s)
    (SourceLinearSimultaneousDualR7.lower_semisimple F L p d n lam z hgraph hn) g chi hchi hfix
  have he := ClassicalAmbientRawProjectiveR8.inverse_conjugacy_val F L p D b
    (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k)
    (lowerToUpperDual (F:=F) (L:=L) D s) x hx
  exact SourceLinearSimultaneousWordWeightsR8.mixed_weights F L p d n lam hn z hgraph
    b (iterateFrobeniusEquiv L p k) x.val x.property he

end Mixed

end Feit.SourceLinearSeriesWordWeightsR8
