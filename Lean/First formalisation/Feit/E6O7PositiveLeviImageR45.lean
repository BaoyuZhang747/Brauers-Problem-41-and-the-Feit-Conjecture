import Feit.E6O7AlgebraicSeriesPairR45
import Feit.ImportedAlgebraicGeometryIdealSheafFunctorialR46

/-! Positive Levi isogeny image input, using existing mathlib scheme
results. A dominant endomorphism of the reduced chosen Levi is
scheme-theoretically dominant, so precomposing any inclusion preserves
its schematic image. Thus the universal image equation in the original
pair-word caller is derived from the precise geometric inputs; no inverse
Frobenius or inference from finite-point equality is made. Actual
Steinberg-isogeny dominance/reduced Levi applicability remains explicit. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7PositiveLeviImageR45
open AlgebraicSchemeActionR8 E6O7AlgebraicSeriesPairR45

variable (k : Type) [Field k]
  {L G : Grp (Over (Spec (CommRingCat.of k)))}
  (psi : End L) [IsDominant psi.hom.hom.left]
  [IsReduced L.X.left]

theorem positive_source_image (f : L ⟶ G) :
    (psi ≫ f).hom.hom.left.ker = f.hom.hom.left.ker := by
  -- The retained mathlib proof of of_isDominant (SchemeTheoreticallyDominant,
  -- lines 61--66), stated directly as the needed kernel equation. This avoids
  -- importing its unused flat-base-change theory and preserves all premises.
  have hker : psi.hom.hom.left.ker = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff,
      ← SetLike.coe_injective.eq_iff, TopologicalSpace.Closeds.coe_top,
      ← Set.univ_subset_iff, ← psi.hom.hom.left.denseRange.closure_eq,
      psi.hom.hom.left.ker.support.isClosed.closure_subset_iff]
    exact psi.hom.hom.left.range_subset_ker_support
  change (psi.hom.hom.left ≫ f.hom.hom.left).ker = f.hom.hom.left.ker
  rw [Scheme.Hom.ker_comp, hker, Scheme.IdealSheafData.map_bot]

variable {A X : Type} [Group A] [MulAction A X]
  (D : LeviImages k G (X := X)) (representative : A → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)

include himage in
theorem levi_mem_of_positive_square (x : X) (a : A) (psiL : End (D.group x))
    [IsDominant psiL.hom.hom.left] [IsReduced (D.group x).X.left]
    (hsquare : D.inclusion x ≫ representative a = psiL ≫ D.inclusion x) :
    a ∈ MulAction.stabilizer A x :=
  levi_mem_of_square k G D representative himage x a psiL hsquare
    (positive_source_image k psiL (D.inclusion x))

end Feit.E6O7PositiveLeviImageR45
