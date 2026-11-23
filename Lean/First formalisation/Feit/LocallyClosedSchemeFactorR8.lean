import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.Topology.LocallyClosed

/-! An explicit locally closed scheme factorization and its base change.

This is input-free geometry on actual morphisms. It does not supply a quotient,
identify an orbit, or assert that a Lang locus is closed. The ordinary fiber
product inherits a closed-then-open presentation through the canonical
pullback-pasting isomorphism.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Feit.LocallyClosedSchemeFactorR8
universe u

/-- Concrete geometric data for a locally closed immersion. -/
structure Factorization {X Y : Scheme.{u}} (f : X ⟶ Y) where
  middle : Scheme.{u}
  closedPart : X ⟶ middle
  openPart : middle ⟶ Y
  closed_immersion : IsClosedImmersion closedPart
  open_immersion : IsOpenImmersion openPart
  factorization : closedPart ≫ openPart = f

variable {X Y T : Scheme.{u}} {f : X ⟶ Y}

/-- The actual map is an embedding with surjective maps on stalks. -/
theorem preimmersion (p : Factorization f) : IsPreimmersion f := by
  letI := p.closed_immersion
  letI := p.open_immersion
  rw [← p.factorization]
  infer_instance

/-- The underlying image is locally closed, without a closedness claim. -/
theorem locallyClosed_range (p : Factorization f) : IsLocallyClosed (Set.range f) := by
  letI := p.closed_immersion
  letI := p.open_immersion
  rw [← p.factorization, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact p.closedPart.isClosedEmbedding.isClosed_range.isLocallyClosed.image
    p.openPart.isOpenEmbedding.isInducing
    p.openPart.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- Base change of the presentation on the ordinary, actual fiber product. -/
def pullbackFactor (p : Factorization f) (g : T ⟶ Y) :
    Factorization (pullback.snd f g) := by
  rcases p with ⟨Z, c, o, hc, ho, h⟩
  subst f
  letI := hc
  letI := ho
  refine ⟨pullback o g,
    (pullbackRightPullbackFstIso o g c).inv ≫ pullback.snd c (pullback.fst o g),
    pullback.snd o g, inferInstance, inferInstance, ?_⟩
  exact pullbackRightPullbackFstIso_inv_snd_snd o g c

/-- Base change retains the actual embedding and stalk-surjectivity conditions. -/
theorem pullback_preimmersion (p : Factorization f) (g : T ⟶ Y) :
    IsPreimmersion (pullback.snd f g) :=
  preimmersion (pullbackFactor p g)

/-- Base change retains local closedness of the actual image. -/
theorem pullback_locallyClosed_range (p : Factorization f) (g : T ⟶ Y) :
    IsLocallyClosed (Set.range (pullback.snd f g)) :=
  locallyClosed_range (pullbackFactor p g)

end Feit.LocallyClosedSchemeFactorR8
