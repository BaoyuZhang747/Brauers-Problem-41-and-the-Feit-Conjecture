import Feit.ProjectiveSourceNormDefectR7
import Feit.ScalarLabelOrbitWeightsR6
import Feit.ScalarLabelAllGraphWeightsR6
import Feit.SpecialCentralizerImageLangR7

/-! The actual original source label supplies full-projective-centralizer
containment. Scalar stabilization and determinant one therefore force the
ordered defect into the SAME special weight centralizer, for both orbit
weights and all-pair graph weights. No defect-membership premise occurs. -/
noncomputable section
open scoped Classical
namespace Feit.ScalarLabelNormDefectR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open CorrectedAutomorphismNormR6 ProjectiveSourceNormDefectR7
variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

theorem scalar_norm (f F : MulAut (GeneralLinearGroup (Index L phi d n lam) L))
    (sigma : MulAut Lˣ)
    (hscalar : ∀ c,f (GeneralLinearGroup.scalar _ c)=GeneralLinearGroup.scalar _ (sigma c))
    (r : ℕ) (hroot : f^r=F) (y : SpecialLinearGroup (Index L phi d n lam) L) (z : Lˣ)
    (hfixed : F (matrix L phi d n lam)=matrix L phi d n lam)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*f) (matrix L phi d n lam)=
      GeneralLinearGroup.scalar _ z*matrix L phi d n lam) :
    orderedNorm f (SpecialLinearGroup.toGL y) r*matrix L phi d n lam*
      (orderedNorm f (SpecialLinearGroup.toGL y) r)⁻¹=
        GeneralLinearGroup.scalar _ (orderedNorm sigma z r)*matrix L phi d n lam :=
  norm_conjugates _ L f F sigma hscalar r hroot (matrix L phi d n lam)
    (SpecialLinearGroup.toGL y) z hfixed hs

theorem orbit_defect (f F : MulAut (GeneralLinearGroup (Index L phi d n lam) L))
    (sigma : MulAut Lˣ)
    (hscalar : ∀ c,f (GeneralLinearGroup.scalar _ c)=GeneralLinearGroup.scalar _ (sigma c))
    (hdet : ∀ g,GeneralLinearGroup.det (f g)=sigma (GeneralLinearGroup.det g))
    (r : ℕ) (hroot : f^r=F) (y : SpecialLinearGroup (Index L phi d n lam) L) (z : Lˣ)
    (hfixed : F (matrix L phi d n lam)=matrix L phi d n lam)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*f) (matrix L phi d n lam)=
      GeneralLinearGroup.scalar _ z*matrix L phi d n lam) :
    orderedNorm f (SpecialLinearGroup.toGL y) r∈SpecialCentralizerImageLangR7.image
      (Index L phi d n lam) (ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam) L := by
  rw [SpecialCentralizerImageLangR7.image_eq]
  exact ⟨ScalarLabelOrbitWeightsR6.fullCentralizer_le L phi d n lam
      (norm_mem_full _ L f F sigma hscalar r hroot (matrix L phi d n lam)
        (SpecialLinearGroup.toGL y) z hfixed hs),
    norm_det_one _ L f sigma hdet (SpecialLinearGroup.toGL y) (Units.ext y.property) r⟩

theorem allPair_defect (a : Lˣ)
    (hgraph : ∀ x,weight L phi d n lam (a*x⁻¹)=weight L phi d n lam x)
    (f F : MulAut (GeneralLinearGroup (Index L phi d n lam) L)) (sigma : MulAut Lˣ)
    (hscalar : ∀ c,f (GeneralLinearGroup.scalar _ c)=GeneralLinearGroup.scalar _ (sigma c))
    (hdet : ∀ g,GeneralLinearGroup.det (f g)=sigma (GeneralLinearGroup.det g))
    (r : ℕ) (hroot : f^r=F) (y : SpecialLinearGroup (Index L phi d n lam) L) (z : Lˣ)
    (hfixed : F (matrix L phi d n lam)=matrix L phi d n lam)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*f) (matrix L phi d n lam)=
      GeneralLinearGroup.scalar _ z*matrix L phi d n lam) :
    orderedNorm f (SpecialLinearGroup.toGL y) r∈SpecialCentralizerImageLangR7.image
      (Index L phi d n lam) (ScalarLabelAllGraphWeightsR6.sourceWeights L phi d n lam a hgraph) L := by
  rw [SpecialCentralizerImageLangR7.image_eq]
  exact ⟨ScalarLabelAllGraphWeightsR6.fullCentralizer_le L phi d n lam a hgraph
      (norm_mem_full _ L f F sigma hscalar r hroot (matrix L phi d n lam)
        (SpecialLinearGroup.toGL y) z hfixed hs),
    norm_det_one _ L f sigma hdet (SpecialLinearGroup.toGL y) (Units.ext y.property) r⟩

end Feit.ScalarLabelNormDefectR7
