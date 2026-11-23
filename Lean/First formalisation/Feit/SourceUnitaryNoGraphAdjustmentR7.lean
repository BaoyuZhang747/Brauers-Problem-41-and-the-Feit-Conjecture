import Feit.SourceUnitaryNoGraphRootR7
import Feit.SourceScalarFiniteAdjustmentR7

/-! Original no-pure-graph SU stabilizer data produce the actual normalized
root, scalar correction, LEFT norm cancellation and original finite SU conjugator.
No source scalar law, subgroup-action square, defect or root arithmetic is supplied.
Old cycle/root-field Lang remains explicit. The left factor is algebraic, not claimed rational. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryNoGraphAdjustmentR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryMatrixActionsR7 FiniteFieldFixedMatricesR3
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open SourceConjugateCentralizerLangR7.Unitary
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
local notation "H" => SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang
local notation "HE" => SourceUnitaryLangDescentR6.solution_equation F L (commonLevel n) n alpha hn hLang
local notation "S" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "SP" => SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e


variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]


open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6 WeightCycleProductCoordinatesR7
variable (P : Type) [Field P] [Finite P] [Algebra P L] [Algebra.IsAlgebraic P L]
  (hP : Nat.card P=p) (f : ℕ) (hq : Nat.card F=p^f)
local notation "II" => ScalarLabelProjectiveCentralizerR6.Index L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha
local notation "hw" => SourceUnitaryCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha
local notation "r0" => Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "k0" => f/r0

include hE2 hrho hchi hsep hGU hKL hPerfect hSimple hP hq in
theorem original_adjustment (h3 : 3≤n)
    (hno : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∉
        StandardUnitaryStabilizerImageR7.image F K hquad n chi)
    (hEven : ∀ o : Orbits II W E hw, Even (length II W E hw o) →
      letI : Finite (field F L (length II W E hw o)) := finite F L _ (length_pos II W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length II W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length II W E hw o))
      LinearStatement (field F L (length II W E hw o)) L)
    (hOdd : ∀ o : Orbits II W E hw, Odd (length II W E hw o) →
      letI : Finite (field F L (length II W E hw o)) := finite F L _ (length_pos II W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length II W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length II W E hw o))
      UnitaryStatement (field F L (length II W E hw o)) L)
    (hRoot : ∀ hk : 0<k0,
      letI : Finite (field P L k0) := finite P L k0 hk
      letI : Algebra.IsAlgebraic (field P L k0) L := Algebra.IsAlgebraic.tower_top (K:=P) (field P L k0)
      UnitaryStatement (field P L k0) L) :
    Odd r0 ∧ r0∣f ∧ 0<k0 ∧ k0*r0=f ∧
    StandardUnitaryStabilizerImageR7.image F K hquad n chi=Subgroup.zpowers
      (SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)*
        StandardUnitaryCyclicOuterR7.frobeniusClass F K hquad n p^k0) ∧
    (unitaryRoot (Fin n) L p k0)^r0=unitaryFrobenius F L n ∧
    ∃ (z : fixedTorus (inverseFrobenius F L) 1) (y : SpecialLinearGroup (Fin n) L)
      (l : image F L (commonLevel n) n alpha W H) (v : standardSU F K hquad n),
      (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k0)
        (coordinate F L (commonLevel n) n alpha H S)=
          GeneralLinearGroup.scalar _ z.val⁻¹*coordinate F L (commonLevel n) n alpha H S ∧
      orderedNorm (unitaryRoot (Fin n) L p k0) (l.val*SpecialLinearGroup.toGL y) r0=1 ∧
      unitaryFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k0))^r0=
        element _ 1 (unitaryFrobenius F L n) ∧
      element _ (unitEmbedding e.toRingHom v.val) 1*element _ 1 (unitaryRoot (Fin n) L p k0)*
        (element _ (unitEmbedding e.toRingHom v.val) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k0) := by
  obtain ⟨hr,hd,hk,hkr,hgen,hpow,z,y,hs⟩ := SourceUnitaryNoGraphRootR7.original_root
    h hb hJordan hGU hsep F K L hquad e hGrove hLang p psi U hE2 n hn alpha rho hrho chi hchi hKL
    h3 f hq hno
  obtain ⟨l,v,hnorm,hfixed,hpower,hconj⟩ := SourceScalarFiniteAdjustmentR7.Unitary.adjustment
    P F L (commonLevel n) n alpha p hP K hquad e hn H HE k0 r0 f hk hr hkr hq y z.val⁻¹ hs hEven hOdd (hRoot hk)
  exact ⟨hr,hd,hk,hkr,hgen,hpow,z,y,l,v,hs,hnorm,hfixed,hpower,hconj⟩
end Feit.SourceUnitaryNoGraphAdjustmentR7
