import Feit.ScalarLabelOrbitWeightsR6
import Feit.ScalarLabelAffineOrbitActionR6
import Feit.WeightCentralizerGraphSemilinearR6

/-! Every weight-preserving affine multiplicative action on the original
scalar labels preserves the SAME full-orbit centralizer. Both coefficient
and inverse-transpose coefficient actions are handled over every coefficient
ring. This does not require separate graph fixedness in a mixed outer word. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelOrbitSemilinearR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelOrbitWeightsR6 ScalarLabelAffineOrbitActionR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (sigma : MulAut Lˣ) (c : Lˣ)
  (hinv : ∀x,weight L phi d n lam (c*sigma x)=weight L phi d n lam x)
include hinv

theorem affine_fibers (i j : Index L phi d n lam) :
    sourceWeights L phi d n lam (indexAction L phi d n lam sigma c hinv i)=
      sourceWeights L phi d n lam (indexAction L phi d n lam sigma c hinv j) ↔
    sourceWeights L phi d n lam i=sourceWeights L phi d n lam j :=
  fibers_equivariant L phi d n lam (indexAction L phi d n lam sigma c hinv)
    (orbitAction L phi d n lam sigma c hinv)
    (fun i => (orbitAction_class L phi d n lam sigma c hinv i).symm) i j

variable (A : Type*) [CommRing A] (f : A ≃+* A)

theorem coefficients_GL (g : GeneralLinearGroup (Index L phi d n lam) A) :
    WeightCentralizerSemilinearR6.reindex (Index L phi d n lam) A
      (indexAction L phi d n lam sigma c hinv) (GeneralLinearGroup.map f.toRingHom g) ∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔
    g ∈ GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam) A :=
  WeightCentralizerSemilinearR6.semilinear_mem _ _ A _
    (affine_fibers L phi d n lam sigma c hinv) f g

theorem coefficients_SL (g : SpecialLinearGroup (Index L phi d n lam) A) :
    SpecialLinearCorrectedGraphR6.reindex (Index L phi d n lam) A
      (indexAction L phi d n lam sigma c hinv) (SpecialLinearGroup.map f.toRingHom g) ∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔
    g ∈ SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam) A := by
  change SpecialLinearGroup.toGL
    (SpecialLinearCorrectedGraphR6.reindex (Index L phi d n lam) A
      (indexAction L phi d n lam sigma c hinv) (SpecialLinearGroup.map f.toRingHom g)) ∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔ _
  have hs : SpecialLinearGroup.toGL
    (SpecialLinearCorrectedGraphR6.reindex (Index L phi d n lam) A
      (indexAction L phi d n lam sigma c hinv) (SpecialLinearGroup.map f.toRingHom g)) =
      WeightCentralizerSemilinearR6.reindex (Index L phi d n lam) A
        (indexAction L phi d n lam sigma c hinv)
        (GeneralLinearGroup.map f.toRingHom (SpecialLinearGroup.toGL g)) := Units.ext rfl
  rw [hs]
  exact coefficients_GL L phi d n lam sigma c hinv A f (SpecialLinearGroup.toGL g)

theorem graph_coefficients_GL (g : GeneralLinearGroup (Index L phi d n lam) A) :
    GeneralLinearCorrectedGraphR6.corrected (Index L phi d n lam) A
      (indexAction L phi d n lam sigma c hinv) (GeneralLinearGroup.map f.toRingHom g) ∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔
    g ∈ GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam) A :=
  WeightCentralizerGraphSemilinearR6.graph_semilinear_mem _ _ A _
    (affine_fibers L phi d n lam sigma c hinv) f g

theorem graph_coefficients_SL (g : SpecialLinearGroup (Index L phi d n lam) A) :
    SpecialLinearCorrectedGraphR6.corrected (Index L phi d n lam) A
      (indexAction L phi d n lam sigma c hinv) (SpecialLinearGroup.map f.toRingHom g) ∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔
    g ∈ SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam) A :=
  WeightCentralizerGraphSemilinearR6.special_graph_semilinear_mem _ _ A _
    (affine_fibers L phi d n lam sigma c hinv) f g

end Feit.ScalarLabelOrbitSemilinearR6
