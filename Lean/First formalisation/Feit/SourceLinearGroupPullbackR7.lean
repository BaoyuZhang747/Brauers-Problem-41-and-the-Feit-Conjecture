import Feit.SourceLinearAlgebraDescentR7
import Feit.SourceLinearSpecialGroupR7
import Feit.ConjugateWeightGroupPullbackR7

/-! Categorical group-scheme base change for the ORIGINAL linear source
matrix algebra, using its SAME chosen Lang matrix. The original full scalar
orbit and compensated graph all-pair weights discharge Frobenius fibre
preservation. These are actual group isomorphisms, not finite-point or
scheme-only identifications. The exact old Lang and descent inputs remain
explicit; no new Levi or character assertion is introduced. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Matrix
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearGroupPullbackR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceLinearRationalAlgebraR7 SourceLinearLangChoiceR6 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L (Fin n))
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam

def unitPullback (w : S → ℤ) : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (MatrixSubalgebraUnitSchemeR7.unitGroup F (Fin n) (algebra F L d n lam hn hLang w))

def specialPullback (w : S → ℤ) : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n) (algebra F L d n lam hn hLang w))

def unitIso (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    unitPullback F L d n lam hn hLang w ≅
      GeneralLinearCentralizerSchemeR6.centralizerGroup L (Fin n) (standardWeights F L d n lam w) :=
  ConjugateWeightGroupPullbackR7.unitIso F L (Fin n)
    (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang) hDescent

def specialIso (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    specialPullback F L d n lam hn hLang w ≅
      SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (standardWeights F L d n lam w) :=
  ConjugateWeightGroupPullbackR7.specialIso F L (Fin n)
    (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang) hDescent

theorem unitIso_underlying (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    (unitIso F L d n lam hn hLang hDescent w hw).hom.hom.hom.left=
      (pullbackSymmetry ..).hom ≫
        (ConjugateWeightSchemeBaseChangeR7.unitIso F L (Fin n)
          (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
          (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
          (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
          (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang)
          hDescent).hom.left :=
  ConjugateWeightGroupPullbackR7.unitIso_underlying F L (Fin n) _ _ _ _ _ hDescent

theorem specialIso_underlying (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    (specialIso F L d n lam hn hLang hDescent w hw).hom.hom.hom.left=
      (pullbackSymmetry ..).hom ≫
        (ConjugateWeightSchemeBaseChangeR7.specialIso F L (Fin n)
          (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
          (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
          (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
          (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang)
          hDescent).hom.left :=
  ConjugateWeightGroupPullbackR7.specialIso_underlying F L (Fin n) _ _ _ _ _ hDescent

theorem unitIso_projection (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    (unitIso F L d n lam hn hLang hDescent w hw).hom.hom.hom.left ≫
      (GeneralLinearCentralizerSchemeR6.centralizerGroup L (Fin n) (standardWeights F L d n lam w)).X.hom=
        pullback.snd (MatrixSubalgebraUnitSchemeR7.unitGroup F (Fin n)
          (algebra F L d n lam hn hLang w)).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (unitIso F L d n lam hn hLang hDescent w hw).hom.hom.hom.w

theorem specialIso_projection (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) :
    (specialIso F L d n lam hn hLang hDescent w hw).hom.hom.hom.left ≫
      (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (standardWeights F L d n lam w)).X.hom=
        pullback.snd (MatrixSubalgebraSpecialSchemeR7.specialGroup F (Fin n)
          (algebra F L d n lam hn hLang w)).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (specialIso F L d n lam hn hLang hDescent w hw).hom.hom.hom.w

local notation "W₀" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam

def orbitUnitIso : unitPullback F L d n lam hn hLang W₀ ≅
    GeneralLinearCentralizerSchemeR6.centralizerGroup L (Fin n) (standardWeights F L d n lam W₀) :=
  unitIso F L d n lam hn hLang hDescent W₀ (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam)

def orbitSpecialIso : specialPullback F L d n lam hn hLang W₀ ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (standardWeights F L d n lam W₀) :=
  specialIso F L d n lam hn hLang hDescent W₀ (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam)

variable (z : Lˣ)
  (hgraph : ∀ x,weight L (scalarFrobenius F L) d n lam (z*x⁻¹)=
    weight L (scalarFrobenius F L) d n lam x)
local notation "W₁" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z hgraph

def graphUnitIso : unitPullback F L d n lam hn hLang W₁ ≅
    GeneralLinearCentralizerSchemeR6.centralizerGroup L (Fin n) (standardWeights F L d n lam W₁) :=
  unitIso F L d n lam hn hLang hDescent W₁ (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z hgraph)

def graphSpecialIso : specialPullback F L d n lam hn hLang W₁ ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (standardWeights F L d n lam W₁) :=
  specialIso F L d n lam hn hLang hDescent W₁ (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z hgraph)

end Feit.SourceLinearGroupPullbackR7
