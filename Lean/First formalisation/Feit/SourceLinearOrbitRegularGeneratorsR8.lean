import Feit.SourceLinearSeriesWordWeightsR8
import Feit.SourceLinearRegularSourceWordR8
import Feit.StandardLinearRegularStabilizerR8
import Feit.SourceLinearRegularCharacterCoverR8

/-! Actual original outer-stabilizer generators produce literal SAME-source
regular words with full character-stabilizer image. Their multiplicity
conditions are derived from the arbitrary original upper-series character;
there is no Green association or generator covariance premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearOrbitRegularGeneratorsR8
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


local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)

include hclosed hp hchar hEquivariance hPartition hAmbient hKL hPerfect hSimple hn3 hq hno in
theorem exists_generators (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃b : Bool,∃c : fixedTorus (scalarFrobenius F L) 1,∃hc : ∀x,weight L (scalarFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k0) x)=weight L (scalarFrobenius F L) d n lam x,
      (SourceLinearRegularCharacterCoverR8.A F n p chi (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k0 c hc hLang)).map
        (StandardLinearRegularExtensionR8.action F n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  obtain ⟨_,_,_,_,dd,hdd,_,hgen,⟨g,hg⟩⟩ := StandardLinearNoGraphArithmeticR7.noGraph_arithmetic F (Fin n) p hKL (by simpa using hn3) f hq chi hno
  obtain ⟨b,hb⟩ : ∃b : Bool,(if b then 1 else 0 : ℕ)=dd := by
    by_cases h0 : dd=0
    · exact ⟨false,by simp only [Bool.false_eq_true,if_false];exact h0.symm⟩
    · exact ⟨true,by simp only [if_true];omega⟩
  have hw : SourceOptionalWordActionR8.linear F n b (SourceOptionalWordActionR8.linearPrimeRing F p k0)=(StandardLinearAutomorphismsR3.graph F (Fin n))^dd*(StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k0 := by
    rw [SourceOptionalWordActionR8.linear_primeWord F p n,←hb]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,pow_zero,pow_one]
  have hg' : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*SourceOptionalWordActionR8.linear F n b (SourceOptionalWordActionR8.linearPrimeRing F p k0)) chi=chi := by
    rw [hw]
    exact hg
  obtain ⟨c,hc⟩ := SourceLinearSeriesWordWeightsR8.orbit_weights F L p d n lam hn hLang psi U hEquivariance hPartition hAmbient
    b k0 (SourceOptionalWordActionR8.linearPrimeRing F p k0) (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k0) g chi hchi hg'
  refine ⟨b,c,hc,?_⟩
  apply StandardLinearRegularStabilizerR8.image_of_outer_generators F n p hKL hn3 chi
  simpa only [SourceLinearRegularSourceWordR8.sourceWord,
    StandardLinearRegularWordR8.projection_word,hb,sup_idem] using hgen.le

end Feit.SourceLinearOrbitRegularGeneratorsR8
