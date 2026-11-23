import Feit.SourceLinearFrobeniusGraphR6
import Feit.SourceLinearFrobeniusFieldR6
import Feit.SourceLinearFrobeniusCoordinatesR6

/-! The SAME original diagonal source matrix is an actual element of its
corrected Frobenius fixed group. Original degree-one torus scalars give
central elements there. The genuine graph and field restrictions send
this same point to their derived scalar multiples, inside that fixed group.
No source point replacement, standard-GL identification or Lang input. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFixedSourcePointR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelWeightedSupportR6
open ScalarLabelProjectiveCentralizerR6 SourceLinearFrobeniusCentralizerR6
open LangFixedTransporterR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

def sourcePoint : fixedSubgroup (corrected F L d n lam) :=
  ⟨matrix L (scalarFrobenius F L) d n lam, corrected_source_matrix F L d n lam⟩

theorem sourcePoint_val : (sourcePoint F L d n lam).val =
    matrix L (scalarFrobenius F L) d n lam := rfl

def scalarHom : fixedTorus (scalarFrobenius F L) 1 →*
    fixedSubgroup (corrected F L d n lam) where
  toFun c := ⟨GeneralLinearGroup.scalar _ c.val, by
    change corrected F L d n lam (GeneralLinearGroup.scalar _ c.val) =
      GeneralLinearGroup.scalar _ c.val
    rw [SourceLinearFrobeniusCoordinatesR6.corrected_scalar]
    have hc : scalarFrobenius F L c.val = c.val := by
      have hp := c.property
      change (scalarFrobenius F L)^[1] c.val = c.val at hp
      simpa only [Function.iterate_one] using hp
    exact congrArg (GeneralLinearGroup.scalar _) hc⟩
  map_one' := Subtype.ext (map_one (GeneralLinearGroup.scalar _))
  map_mul' a b := Subtype.ext (map_mul (GeneralLinearGroup.scalar _) a.val b.val)

theorem scalarHom_val (c : fixedTorus (scalarFrobenius F L) 1) :
    (scalarHom F L d n lam c).val = GeneralLinearGroup.scalar _ c.val := rfl

theorem scalar_commutes (c : fixedTorus (scalarFrobenius F L) 1)
    (g : fixedSubgroup (corrected F L d n lam)) :
    scalarHom F L d n lam c*g = g*scalarHom F L d n lam c := by
  apply Subtype.ext
  exact GeneralLinearGroup.scalar_commute c.val g.val

theorem graph_sourcePoint (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀ x, weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹) =
      weight L (scalarFrobenius F L) d n lam x) :
    SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hgraph
      (sourcePoint F L d n lam) = scalarHom F L d n lam z⁻¹*sourcePoint F L d n lam := by
  apply Subtype.ext
  exact ScalarLabelGraphPermutationR6.corrected_source_matrix L (scalarFrobenius F L) d n lam z.val hgraph

theorem field_sourcePoint (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
    (hfield : ∀ x, weight L (scalarFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x) =
      weight L (scalarFrobenius F L) d n lam x) :
    SourceLinearFrobeniusFieldR6.fieldOnFixed F L d n lam sigma c hfield
      (sourcePoint F L d n lam) = scalarHom F L d n lam c⁻¹*sourcePoint F L d n lam := by
  apply Subtype.ext
  exact ScalarLabelFieldCentralizerR6.corrected_source_matrix L (scalarFrobenius F L) d n lam sigma c.val hfield

end Feit.SourceLinearFixedSourcePointR6
