import Feit.SourceUnitaryInverseDualParameterR7
import Feit.ClassicalBlockConcreteDatumR7

/-! Original Unitary all-orbit/all-pair labels supply an actual lower rational
dual parameter in the inverse-e model. Diagonal semisimplicity and FULL
algebraic/rational centralizer containment are proved, not supplied fields.
This constructs no DL character or old published-input inhabitant. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryConcreteDualR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open GeneralLinearWeightCentralizerR6 SourceUnitaryInverseDualParameterR7
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "e" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "a" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "s₀" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam

def datum (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) : BlockDatum F L :=
  ClassicalBlockConcreteDatumR7.blockDatum F L n hn e true (weights F L d n lam w)
    (SourceStandardFrobeniusIndexR7.transfer_fibers a E w hw)

def lowerParameter (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L) :
    rationalDual F L (datum F L d n lam hn w hw) true := by
  refine ⟨parameter F L d n lam w hw,?_,?_⟩
  · exact parameter_fixed F L d n lam w hw
  · exact parameter_full_contained F L d n lam w hw hs _ (Commute.refl _)

theorem lowerParameter_val (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L) :
    (lowerParameter F L d n lam hn w hw hs).val=parameter F L d n lam w hw := rfl

theorem lower_semisimple (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L) :
    semisimple F L (datum F L d n lam hn w hw) (lowerParameter F L d n lam hn w hw hs).val := by
  refine ⟨1,eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm ∘ (reversal F L d n lam w hw).symm,?_⟩
  rw [lowerParameter_val,parameter,dual_diagonal]
  simp only [one_mul,inv_one,mul_one]
  rfl

theorem lower_full_algebraic (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L) :
    fullAlgebraicCentralizerContained F L (datum F L d n lam hn w hw)
      (lowerParameter F L d n lam hn w hw hs) := by
  intro x hx
  exact parameter_full_contained F L d n lam w hw hs x hx

theorem lower_full_rational (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L) :
    fullCentralizerContained F L (datum F L d n lam hn w hw)
      (lowerParameter F L d n lam hn w hw hs) := by
  intro x hx
  exact lower_full_algebraic F L d n lam hn w hw hs x.val hx

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "h₀" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam

def orbitParameter : rationalDual F L (datum F L d n lam hn W₀ h₀) true :=
  lowerParameter F L d n lam hn W₀ h₀
    (ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam)

theorem orbit_semisimple : semisimple F L (datum F L d n lam hn W₀ h₀)
    (orbitParameter F L d n lam hn).val := lower_semisimple F L d n lam hn W₀ h₀ _

theorem orbit_full_algebraic : fullAlgebraicCentralizerContained F L
    (datum F L d n lam hn W₀ h₀) (orbitParameter F L d n lam hn) :=
  lower_full_algebraic F L d n lam hn W₀ h₀ _

theorem orbit_full_rational : fullCentralizerContained F L
    (datum F L d n lam hn W₀ h₀) (orbitParameter F L d n lam hn) :=
  lower_full_rational F L d n lam hn W₀ h₀ _

variable (z : Lˣ)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z hgraph
local notation "h₁" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z hgraph

def graphParameter : rationalDual F L (datum F L d n lam hn W₁ h₁) true :=
  lowerParameter F L d n lam hn W₁ h₁
    (ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam z hgraph)

theorem graph_semisimple : semisimple F L (datum F L d n lam hn W₁ h₁)
    (graphParameter F L d n lam hn z hgraph).val := lower_semisimple F L d n lam hn W₁ h₁ _

theorem graph_full_algebraic : fullAlgebraicCentralizerContained F L
    (datum F L d n lam hn W₁ h₁) (graphParameter F L d n lam hn z hgraph) :=
  lower_full_algebraic F L d n lam hn W₁ h₁ _

theorem graph_full_rational : fullCentralizerContained F L
    (datum F L d n lam hn W₁ h₁) (graphParameter F L d n lam hn z hgraph) :=
  lower_full_rational F L d n lam hn W₁ h₁ _

end Feit.SourceUnitaryConcreteDualR7
