import Feit.SourceLinearRationalProjectiveR6
import Feit.ScalarCommutantTransportR6
import Feit.StandardLinearAbsoluteCommutantR6
import Feit.BlockProjectorCommutantR6

/-! Properness of the actual finite rational GL and SL subgroups from two
supported original full-scalar-stabilizer orbits. The original SL matrix
commutant is proved scalar by transvections, then transported through the
SAME h and index reindexing. A genuine block projector detects properness.
No finite-point density, rational-properness or commutant premise is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalProperR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFixedReindexR6 FiniteClassicalLangStatementR6
open SourceLinearRationalCentralizerR6 ScalarLabelWeightedSupportR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0 < n) (hLang : LinearStatement F L)

def specialRepresentation : SpecialLinearGroup (Fin n) F →*
    GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L :=
  (SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang).comp SpecialLinearGroup.toGL

theorem specialRepresentation_eq : specialRepresentation F L d n lam hn hLang =
    ScalarCommutantTransportR6.pullback L (indexEquiv F L d n lam)
      (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)
      ((FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)).comp SpecialLinearGroup.toGL) := by
  apply MonoidHom.ext
  intro g
  change SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang
    (SpecialLinearGroup.toGL g) = _
  rw [pullback_formula]
  rfl

theorem specialRepresentation_commutant (A : Matrix (Index L (scalarFrobenius F L) d n lam)
    (Index L (scalarFrobenius F L) d n lam) L)
    (hA : ∀ g : SpecialLinearGroup (Fin n) F,
      A * (specialRepresentation F L d n lam hn hLang g).val =
        (specialRepresentation F L d n lam hn hLang g).val * A) :
    ∃ c : L, A = Matrix.scalar _ c := by
  rw [specialRepresentation_eq] at hA
  exact ScalarCommutantTransportR6.scalar_commutant_pullback L (indexEquiv F L d n lam)
    (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)
    ((FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)).comp SpecialLinearGroup.toGL)
    (fun B hB => StandardLinearAbsoluteCommutantR6.commutant_eq_scalar (Fin n) F L (algebraMap F L) B hB)
    A hA

theorem rationalSL_eq_weight_comap : rationalSL F L d n lam hn hLang =
    (weightCentralizer F L d n lam).comap (specialRepresentation F L d n lam hn hLang) := by
  ext g
  exact rationalSL_matrix_membership F L d n lam hn hLang g

theorem rationalSL_proper_of_weights (i j : Index L (scalarFrobenius F L) d n lam)
    (hij : ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam i ≠
      ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam j) :
    rationalSL F L d n lam hn hLang < ⊤ := by
  rw [rationalSL_eq_weight_comap]
  exact BlockProjectorCommutantR6.centralizer_preimage_proper _ L
    (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam)
    (specialRepresentation F L d n lam hn hLang)
    (specialRepresentation_commutant F L d n lam hn hLang) i j hij

theorem rationalGL_proper_of_weights (i j : Index L (scalarFrobenius F L) d n lam)
    (hij : ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam i ≠
      ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam j) :
    rationalGL F L d n lam hn hLang < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have hm : rationalSL F L d n lam hn hLang = ⊤ := by
    rw [rationalSL_eq_comap, he, Subgroup.comap_top]
  exact (ne_of_lt (rationalSL_proper_of_weights F L d n lam hn hLang i j hij)) hm

theorem proper_of_original_orbits (x y : Lˣ)
    (hx : weight L (scalarFrobenius F L) d n lam x ≠ 0)
    (hy : weight L (scalarFrobenius F L) d n lam y ≠ 0)
    (hxy : x⁻¹*y ∉ WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) d n lam)) :
    rationalGL F L d n lam hn hLang < ⊤ ∧ rationalSL F L d n lam hn hLang < ⊤ := by
  obtain ⟨i, j, hij⟩ := ScalarLabelOrbitWeightsR6.sourceWeights_ne_pair L
    (scalarFrobenius F L) d n lam x y hx hy hxy
  exact ⟨rationalGL_proper_of_weights F L d n lam hn hLang i j hij,
    rationalSL_proper_of_weights F L d n lam hn hLang i j hij⟩

end Feit.SourceLinearRationalProperR6
