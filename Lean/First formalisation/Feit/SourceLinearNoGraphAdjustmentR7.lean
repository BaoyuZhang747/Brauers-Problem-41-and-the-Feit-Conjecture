import Feit.SourceLinearNoGraphRootR7
import Feit.SourceScalarFiniteAdjustmentR7

/-! Original no-pure-graph SL stabilizer data produce the normalized root,
SAME-source scalar correction, LEFT norm cancellation and original finite SL conjugator.
Root arithmetic, scalar law, subgroup restriction and full defect are derived.
Old cycle/root-field Lang remains explicit; the left factor itself need not be rational. -/
noncomputable section
open scoped Classical
namespace Feit.SourceLinearNoGraphAdjustmentR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusCharacterFourierR3 NormalizedLinearSourceCharacterInterfaceR6
open MatrixGraphFrobeniusR3 StandardUnitaryMatrixActionsR7 FiniteFieldFixedMatricesR3
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusFiniteFieldR6 FiniteClassicalLangStatementR6
open SourceConjugateCentralizerLangR7.Linear
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)


local notation "H" => SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang
local notation "S" => ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha
local notation "SP" => SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]


open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6 WeightCycleProductCoordinatesR7
variable (P : Type) [Field P] [Finite P] [Algebra P L] [Algebra.IsAlgebraic P L]
  (hP : Nat.card P=p) (f : ℕ) (hq : Nat.card F=p^f)
local notation "HE" => SourceLinearLangChoiceR6.conjugator_spec F L (commonLevel n) n alpha hn hLang
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
local notation "II" => ScalarLabelProjectiveCentralizerR6.Index L (scalarFrobenius F L) (commonLevel n) n alpha
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha
local notation "hw" => SourceLinearCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha
local notation "r0" => Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/r0

include hE2 hrho hchi hsep hGL hKL hPerfect hSimple hP hq in
theorem original_adjustment (h3 : 3≤n)
    (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∉
      StandardLinearStabilizerImageR7.image F (Fin n) chi)
    (hCycles : ∀ o : Orbits II W E hw,
      letI : Finite (field F L (length II W E hw o)) := finite F L _ (length_pos II W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length II W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length II W E hw o))
      LinearStatement (field F L (length II W E hw o)) L)
    (hRoot : ∀ a : ℕ,a≤1 → ∀ hk : 0<k0,
      letI : Finite (field P L k0) := finite P L k0 hk
      letI : Algebra.IsAlgebraic (field P L k0) L := Algebra.IsAlgebraic.tower_top (K:=P) (field P L k0)
      if a=0 then LinearStatement (field P L k0) L else UnitaryStatement (field P L k0) L) :
    IsCyclic (StandardLinearStabilizerImageR7.image F (Fin n) chi) ∧ r0∣f ∧ 0<k0 ∧ k0*r0=f ∧
    ∃ a : ℕ,a≤1 ∧ Even (a*r0) ∧
    StandardLinearStabilizerImageR7.image F (Fin n) chi=Subgroup.zpowers
      (StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))^a*
        StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k0) ∧
    (linearRoot (Fin n) L p a k0)^r0=linearFrobenius F L n ∧
    ∃ (z : fixedTorus (scalarFrobenius F L) 1) (y : SpecialLinearGroup (Fin n) L)
      (l : image F L (commonLevel n) n alpha W H) (v : SpecialLinearGroup (Fin n) F),
      (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p a k0)
        (coordinate F L (commonLevel n) n alpha H S)=
          GeneralLinearGroup.scalar _ z.val⁻¹*coordinate F L (commonLevel n) n alpha H S ∧
      orderedNorm (linearRoot (Fin n) L p a k0) (l.val*SpecialLinearGroup.toGL y) r0=1 ∧
      linearFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p a k0))^r0=
        element _ 1 (linearFrobenius F L n) ∧
      element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1*element _ 1 (linearRoot (Fin n) L p a k0)*
        (element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p a k0) := by
  obtain ⟨hcyc,hd,hk,hkr,a,ha,hpar,hgen,hpow,z,y,hs⟩ := SourceLinearNoGraphRootR7.original_root
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang hKL h3 f hq hno
  obtain ⟨l,v,hnorm,hfixed,hpower,hconj⟩ := SourceScalarFiniteAdjustmentR7.Linear.adjustment
    P F L (commonLevel n) n alpha p hP hn H HE a k0 r0 f ha hk hpar hkr hq y z.val⁻¹ hs hCycles (hRoot a ha hk)
  exact ⟨hcyc,hd,hk,hkr,a,ha,hpar,hgen,hpow,z,y,l,v,hs,hnorm,hfixed,hpower,hconj⟩
end Feit.SourceLinearNoGraphAdjustmentR7
