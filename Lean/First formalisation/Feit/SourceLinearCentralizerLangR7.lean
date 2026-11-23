import Feit.SpecialWeightCentralizerLangR7
import Feit.SourceLinearFrobeniusCentralizerR6
import Feit.ScalarLabelOrbitSemilinearR6

/-! The ORIGINAL linear source Frobenius restricts to its actual
all-orbit and all-pair special-linear centralizers. Its action is identified
literally with the proved block-cycle action; no action-square premise is
supplied. Positive source rank supplies the original index for the derived
fixed-determinant lift. Every finite cycle-field Lang instance stays explicit. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearCentralizerLangR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SpecialLinearWeightBlocksR6 SpecialWeightCentralizerLangR7
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

theorem corrected_eq_ambient : SourceLinearFrobeniusCentralizerR6.corrected F L d n lam =
    ambient S L E false (qFrobeniusEquiv F L) := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem correctedSL_eq_specialAmbient : SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam =
    specialAmbient S L E false (qFrobeniusEquiv F L) := rfl

theorem orbit_fibers (i j : S) : W₀ (E i)=W₀ (E j) ↔ W₀ i=W₀ j :=
  ScalarLabelOrbitSemilinearR6.affine_fibers L (scalarFrobenius F L) d n lam
    (ScalarLabelFieldCentralizerR6.unitAction L (qFrobeniusEquiv F L)) 1 (SourceLinearFrobeniusCentralizerR6.frobenius_weight F L d n lam) i j

variable (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)

theorem correctedSL_mem (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (g : SpecialLinearGroup S L) :
    SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam g∈specialCentralizer S w L ↔
      g∈specialCentralizer S w L := by
  exact specialAmbient_mem S w L E hw false (qFrobeniusEquiv F L) g

def sourceAction (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) : MulAut (specialCentralizer S w L) where
  toFun g := ⟨SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam g.val,
    (correctedSL_mem F L d n lam w hw g.val).mpr g.property⟩
  invFun g := ⟨(SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam).symm g.val,by
    apply (correctedSL_mem F L d n lam w hw _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul (SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam) g.val k.val)

theorem sourceAction_val (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (g : specialCentralizer S w L) :
    (sourceAction F L d n lam w hw g).val=SourceLinearFrobeniusCentralizerR6.correctedSL F L d n lam g.val := rfl

theorem sourceAction_eq (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) : sourceAction F L d n lam w hw =
    specialAction S w L E hw false (qFrobeniusEquiv F L) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rfl

theorem sourceAction_toGL (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (g : specialCentralizer S w L) :
    SpecialLinearGroup.toGL (sourceAction F L d n lam w hw g).val=
      SourceLinearFrobeniusCentralizerR6.corrected F L d n lam (SpecialLinearGroup.toGL g.val) :=
  SourceLinearFrobeniusCentralizerR6.correctedSL_toGL F L d n lam g.val

theorem source_lang (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hn : 0<n)
    (hLang : ∀ o : Orbits S w E hw,
      letI : Finite (field F L (length S w E hw o)) := finite F L _ (length_pos S w E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S w E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S w E hw o))
      LinearStatement (field F L (length S w E hw o)) L)
    : Function.Surjective (fun x : specialCentralizer S w L =>
      x⁻¹*sourceAction F L d n lam w hw x) := by
  letI : Nonempty S := index_nonempty L (scalarFrobenius F L) d n lam hn
  exact SpecialWeightCentralizerLangR7.linear_lang F L S w E hw
    (Classical.choice (inferInstance : Nonempty S)) hLang

theorem orbit_lang (hn : 0<n)
    (hLang : ∀ o : Orbits S W₀ E (orbit_fibers F L d n lam),
      letI : Finite (field F L (length S W₀ E (orbit_fibers F L d n lam) o)) := finite F L _ (length_pos S W₀ E (orbit_fibers F L d n lam) o)
      letI : Algebra.IsAlgebraic (field F L (length S W₀ E (orbit_fibers F L d n lam) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W₀ E (orbit_fibers F L d n lam) o))
      LinearStatement (field F L (length S W₀ E (orbit_fibers F L d n lam) o)) L)
    : Function.Surjective (fun x : specialCentralizer S W₀ L =>
      x⁻¹*sourceAction F L d n lam W₀ (orbit_fibers F L d n lam) x) :=
  source_lang F L d n lam W₀ (orbit_fibers F L d n lam) hn hLang

variable (z : Lˣ)
  (hgraph : ∀ x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=
    weight L (scalarFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z hgraph

theorem graph_fibers (i j : S) : W₁ (E i)=W₁ (E j) ↔ W₁ i=W₁ j :=
  ScalarLabelAffineOrbitActionR6.weight_fibers L (scalarFrobenius F L) d n lam
    (ScalarLabelFieldCentralizerR6.unitAction L (qFrobeniusEquiv F L)) 1 (SourceLinearFrobeniusCentralizerR6.frobenius_weight F L d n lam) z hgraph i j

theorem graph_lang (hn : 0<n)
    (hLang : ∀ o : Orbits S W₁ E (graph_fibers F L d n lam z hgraph),
      letI : Finite (field F L (length S W₁ E (graph_fibers F L d n lam z hgraph) o)) := finite F L _ (length_pos S W₁ E (graph_fibers F L d n lam z hgraph) o)
      letI : Algebra.IsAlgebraic (field F L (length S W₁ E (graph_fibers F L d n lam z hgraph) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W₁ E (graph_fibers F L d n lam z hgraph) o))
      LinearStatement (field F L (length S W₁ E (graph_fibers F L d n lam z hgraph) o)) L)
    : Function.Surjective (fun x : specialCentralizer S W₁ L =>
      x⁻¹*sourceAction F L d n lam W₁ (graph_fibers F L d n lam z hgraph) x) :=
  source_lang F L d n lam W₁ (graph_fibers F L d n lam z hgraph) hn hLang

end Feit.SourceLinearCentralizerLangR7
