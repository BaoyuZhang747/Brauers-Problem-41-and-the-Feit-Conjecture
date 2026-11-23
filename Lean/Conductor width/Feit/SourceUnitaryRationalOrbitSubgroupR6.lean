import Feit.SourceUnitaryRationalProperR6
import Feit.ScalarLabelOrbitSemilinearR6

/-! The actual full weighted-scalar-orbit centralizer descends through the
SAME registered-Lang coordinates, without a pure graph datum. Its original
GU subgroup and literal SU intersection contain the SAME source projective
centralizer and are proper when two supported scalar orbits differ and n≥3.
No existence of those two orbits, numerical E condition, determinant
surjectivity or rational Levi recognition is asserted. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalOrbitSubgroupR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelWeightedSupportR6 ScalarLabelOrbitWeightsR6
open SourceUnitaryRationalSubgroupR6 SourceUnitaryRationalProjectiveR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def weightCentralizer : Subgroup (GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :=
  GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L (inverseFrobenius F L) d n lam) L

theorem corrected_preserves (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    corrected F L d n lam g∈weightCentralizer F L d n lam ↔g∈weightCentralizer F L d n lam :=
  ScalarLabelOrbitSemilinearR6.graph_coefficients_GL L (inverseFrobenius F L) d n lam
    (inverseFrobenius F L) 1 (frobenius_weight F L d n lam) L
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) g

def subgroupL : Subgroup (standardGU F K hquad n) :=
  rationalL F L d n lam hn hLang K hquad e (sourceWeights L (inverseFrobenius F L) d n lam)

def subgroupM : Subgroup (standardSU F K hquad n) :=
  rationalM F L d n lam hn hLang K hquad e (sourceWeights L (inverseFrobenius F L) d n lam)

theorem subgroupM_eq_comap :
    subgroupM F L d n lam hn hLang K hquad e =
      (subgroupL F L d n lam hn hLang K hquad e).comap (toGU F K hquad n) :=
  rationalM_eq_comap F L d n lam hn hLang K hquad e _

theorem subgroupL_mem (g : standardGU F K hquad n) :
    g∈subgroupL F L d n lam hn hLang K hquad e ↔
      backMatrix F L d n lam hn hLang K hquad e g∈weightCentralizer F L d n lam :=
  mem_rationalL F L d n lam hn hLang K hquad e _ g

theorem subgroupM_mem (g : standardSU F K hquad n) :
    g∈subgroupM F L d n lam hn hLang K hquad e ↔
      backMatrix F L d n lam hn hLang K hquad e (toGU F K hquad n g)∈weightCentralizer F L d n lam := by
  rw [subgroupM_eq_comap]
  exact subgroupL_mem F L d n lam hn hLang K hquad e _

theorem subgroupL_matrix (g : standardGU F K hquad n) :
    g∈subgroupL F L d n lam hn hLang K hquad e ↔
      ∀i j,sourceWeights L (inverseFrobenius F L) d n lam i≠sourceWeights L (inverseFrobenius F L) d n lam j →
        (backMatrix F L d n lam hn hLang K hquad e g).val i j=0 :=
  mem_rationalL_matrix F L d n lam hn hLang K hquad e _ g

theorem original_fullCentralizer_le :
    FullProjectiveCentralizerR6.fullCentralizer L _ (matrix L (inverseFrobenius F L) d n lam)≤
      weightCentralizer F L d n lam :=
  ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam

theorem fullCentralizer_le :
    (FullProjectiveCentralizerR6.fullCentralizer K (Fin n)
      (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val).comap
        (standardGU F K hquad n).subtype ≤subgroupL F L d n lam hn hLang K hquad e := by
  intro g hg
  apply (subgroupL_mem F L d n lam hn hLang K hquad e g).mpr
  have hp := FullProjectiveCentralizerTransportR6.map_mem
    (matrixPullback F L d n lam hn hLang K e) (Units.map e.toMonoidHom)
    (matrixPullback_scalar F L d n lam hn hLang K e)
    (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val g.val hg
  rw [matrixPullback_sourcePoint,matrixPullback_back] at hp
  exact original_fullCentralizer_le F L d n lam hp

theorem special_fullCentralizer_le :
    ((FullProjectiveCentralizerR6.fullCentralizer K (Fin n)
      (SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e).val).comap
        (standardGU F K hquad n).subtype).comap (toGU F K hquad n) ≤
      subgroupM F L d n lam hn hLang K hquad e := by
  rw [subgroupM_eq_comap]
  exact Subgroup.comap_mono (fullCentralizer_le F L d n lam hn hLang K hquad e)

theorem sourcePoint_mem : SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e∈
    subgroupL F L d n lam hn hLang K hquad e := by
  apply fullCentralizer_le F L d n lam hn hLang K hquad e
  apply (FullProjectiveCentralizerR6.mem_fullCentralizer_iff K (Fin n) _ _).mpr
  exact ⟨1,by simp only [map_one,one_mul]; rfl⟩

theorem proper_of_original_orbits (hn3 : 3≤n) (x y : Lˣ)
    (hx : weight L (inverseFrobenius F L) d n lam x≠0)
    (hy : weight L (inverseFrobenius F L) d n lam y≠0)
    (hxy : x⁻¹*y∉WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) d n lam)) :
    subgroupL F L d n lam hn hLang K hquad e < ⊤ ∧
      subgroupM F L d n lam hn hLang K hquad e < ⊤ := by
  obtain ⟨i,j,hij⟩ := sourceWeights_ne_pair L (inverseFrobenius F L) d n lam x y hx hy hxy
  exact ⟨SourceUnitaryRationalProperR6.rationalL_proper F L d n lam hn hLang K hquad e _ hn3 i j hij,
    SourceUnitaryRationalProperR6.rationalM_proper F L d n lam hn hLang K hquad e _ hn3 i j hij⟩

end Feit.SourceUnitaryRationalOrbitSubgroupR6
