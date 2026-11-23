import Feit.EvenDOriginalProductLocusR58
import Feit.ImportedAlgebraicGeometryMorphismsFiniteTypeR6
import Feit.ImportedAlgebraicGeometryMorphismsQuasiCompactR6
import Feit.ImportedAlgebraicGeometryMorphismsSeparatedR12
import Mathlib.Topology.KrullDimension

/-! Transport the existing original regularity along the SAME product-locus
isomorphism. The selected Q/R/P, F/step and original action are unchanged.
The three regularity witnesses below are the original locus witnesses; no
regularity assertion about a newly chosen model is assumed. Applying this
twice supplies the exact six BDR domains after the original locus attachment.
The dimension equality concerns the actual raw schemes, not an arbitrary
cohomology dimension field or a choice of sign. Source-variety identification,
common dual/series applicability and the final hRadical result remain separate. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalProductRegularityR58
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalProductModelsR58
open EvenDOriginalProductQuotientsR58 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientIntersectionMapR8 HomogeneousLangFiberR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private theorem overTransport (P : MorphismProperty Scheme) [P.RespectsIso]
    {S : Scheme} {X Y : Over S} (e : X ≅ Y) (h : P Y.hom) : P X.hom := by
  have ht : P (e.hom.left ≫ Y.hom) :=
    MorphismProperty.RespectsIso.precomp P ((Over.forget S).mapIso e).hom Y.hom h
  rw [Over.w e.hom] at ht
  exact ht

private theorem finiteTypeTransport {S : Scheme} {X Y : Over S}
    (e : X ≅ Y) (h : LocallyOfFiniteType Y.hom) : LocallyOfFiniteType X.hom := by
  let es := (Over.forget S).mapIso e
  have hi : IsOpenImmersion es.hom :=
    @AlgebraicGeometry.IsOpenImmersion.of_isIso _ _ es.hom
      (CategoryTheory.Iso.isIso_hom es)
  have hf : LocallyOfFiniteType es.hom :=
    @AlgebraicGeometry.locallyOfFiniteType_of_isOpenImmersion _ _ es.hom hi
  have hc : LocallyOfFiniteType (es.hom ≫ Y.hom) :=
    @AlgebraicGeometry.locallyOfFiniteType_comp _ _ _ es.hom Y.hom hf h
  change LocallyOfFiniteType (e.hom.left ≫ Y.hom) at hc
  rw [Over.w e.hom] at hc
  exact hc

private theorem quasiCompactTransport {S : Scheme} {X Y : Over S}
    (e : X ≅ Y) (h : QuasiCompact Y.hom) : QuasiCompact X.hom := by
  let es := (Over.forget S).mapIso e
  have hf : QuasiCompact es.hom :=
    @AlgebraicGeometry.quasiCompact_of_isIso _ _ es.hom
      (CategoryTheory.Iso.isIso_hom es)
  have hc : QuasiCompact (es.hom ≫ Y.hom) :=
    @AlgebraicGeometry.quasiCompact_comp _ _ _ es.hom Y.hom hf h
  change QuasiCompact (e.hom.left ≫ Y.hom) at hc
  rw [Over.w e.hom] at hc
  exact hc

variable {k : Type} [Field k]

variable {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
  {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
  (A : ImageParabolics D J n M ell)

local notation "Gprod" => (∏ᶜ fun _ : J => D.G)
local notation "Uprod" => (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
local notation "iOriginal" =>
  (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))
local notation "iModel" =>
  (inclusion k J A.P (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) A.iU ≫
    inclusion k J (fun _ => D.G) A.P A.iP)

variable {V : Grp (Over (Spec (CommRingCat.of k)))} (j : V ⟶ (∏ᶜ fun _ : J => D.G))
  (Q : QuotientData k (∏ᶜ fun _ : J => D.G) (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))) (R : QuotientData k (∏ᶜ fun _ : J => D.G) V j)
  (P : QuotientData k (∏ᶜ fun _ : J => D.G) (pullback (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j) (pullback.fst (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j ≫ (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))))
  (F : End (∏ᶜ fun _ : J => D.G)) (u : (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) ⟶ V) (hu : (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) ≫ F = u ≫ j)


/-- The literal model-side raw locus using the SAME transported quotients. -/
def modelLocus : Over (Spec (CommRingCat.of k)) :=
  locus k (radicalQuotient A Q) R F u
    ((congrArg (fun i => i ≫ F) (product_radical_factor A)).trans hu)
    (orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P))

private def modelIso : modelLocus A j Q R P F u hu ≅
    locus k Q R F u hu (orbit k iOriginal j Q R P) :=
  EvenDOriginalProductLocusR58.locusIso A j Q R P F u hu

/-- Transfer the original three scheme-theoretic regularity facts together. -/
theorem regularity
    (hft : LocallyOfFiniteType (Over.hom (locus k Q R F u hu (orbit k iOriginal j Q R P))))
    (hqc : QuasiCompact (Over.hom (locus k Q R F u hu (orbit k iOriginal j Q R P))))
    (hd : IsClosedImmersion (pullback.diagonal
      (Over.hom (locus k Q R F u hu (orbit k iOriginal j Q R P))))) :
    LocallyOfFiniteType (Over.hom (modelLocus A j Q R P F u hu)) ∧
      QuasiCompact (Over.hom (modelLocus A j Q R P F u hu)) ∧
      IsClosedImmersion (pullback.diagonal (Over.hom (modelLocus A j Q R P F u hu))) := by
  let e := modelIso A j Q R P F u hu
  have hs : IsSeparated (Over.hom (locus k Q R F u hu (orbit k iOriginal j Q R P))) :=
    ⟨hd⟩
  letI : IsSeparated (Over.hom (modelLocus A j Q R P F u hu)) :=
    overTransport (@IsSeparated) e hs
  exact ⟨finiteTypeTransport e hft,
    quasiCompactTransport e hqc, inferInstance⟩

/-- Equality of the actual raw schemes' topological Krull dimensions. -/
theorem dimension :
    topologicalKrullDim (modelLocus A j Q R P F u hu).left =
      topologicalKrullDim (locus k Q R F u hu (orbit k iOriginal j Q R P)).left := by
  let e := (Over.forget (Spec (CommRingCat.of k))).mapIso (modelIso A j Q R P F u hu)
  exact IsHomeomorph.topologicalKrullDim_eq (Scheme.homeoOfIso e)
    (Scheme.homeoOfIso e).isHomeomorph

end Feit.EvenDOriginalProductRegularityR58
