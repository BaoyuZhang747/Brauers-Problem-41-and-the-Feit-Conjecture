import Feit.ScalarLabelFieldCentralizerR6

/-! The actual scalar-label field permutation preserves the same GL/SL
centralizer on every commutative coefficient ring and under any coefficient
ring automorphism. This is a literal matrix statement over all algebras,
including nonreduced rings; no scheme descent or new covariance is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelFieldAllAlgebrasR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelFieldCentralizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (tau : L ≃+* L) (c : Lˣ)
  (hfield : ∀x,weight L phi d n lam (c*unitAction L tau x)=weight L phi d n lam x)
  (z : Lˣ) (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
  (A : Type*) [CommRing A] (f : A ≃+* A)
include hfield hgraph

theorem preserves_GL (g : GeneralLinearGroup (Index L phi d n lam) A) :
    WeightCentralizerSemilinearR6.reindex (Index L phi d n lam) A
      (fieldIndex L phi d n lam tau c hfield) (GeneralLinearGroup.map f.toRingHom g)∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam z hgraph) A ↔
    g∈GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph) A :=
  WeightCentralizerSemilinearR6.semilinear_mem _ _ A
    (fieldIndex L phi d n lam tau c hfield)
    (ScalarLabelAffineOrbitActionR6.weight_fibers L phi d n lam (unitAction L tau) c hfield z hgraph) f g

theorem preserves_SL (g : SpecialLinearGroup (Index L phi d n lam) A) :
    SpecialLinearCorrectedGraphR6.reindex (Index L phi d n lam) A
      (fieldIndex L phi d n lam tau c hfield) (SpecialLinearGroup.map f.toRingHom g)∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam z hgraph) A ↔
    g∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph) A := by
  change SpecialLinearGroup.toGL
    (SpecialLinearCorrectedGraphR6.reindex (Index L phi d n lam) A
      (fieldIndex L phi d n lam tau c hfield) (SpecialLinearGroup.map f.toRingHom g))∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam z hgraph) A ↔ _
  have hs : SpecialLinearGroup.toGL
    (SpecialLinearCorrectedGraphR6.reindex (Index L phi d n lam) A
      (fieldIndex L phi d n lam tau c hfield) (SpecialLinearGroup.map f.toRingHom g))=
      WeightCentralizerSemilinearR6.reindex (Index L phi d n lam) A
        (fieldIndex L phi d n lam tau c hfield)
        (GeneralLinearGroup.map f.toRingHom (SpecialLinearGroup.toGL g)) := Units.ext rfl
  rw [hs]
  exact preserves_GL L phi d n lam tau c hfield z hgraph A f (SpecialLinearGroup.toGL g)

end Feit.ScalarLabelFieldAllAlgebrasR6
