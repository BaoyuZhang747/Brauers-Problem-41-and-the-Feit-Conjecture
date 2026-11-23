import Feit.EvenDOriginalImageTransitionsR58
import Feit.AffineFiniteProductInjectionR8
import Feit.HomogeneousQuotientProductNaturalityR8

/-! Finite products of the SAME positive-image transitions have injective
coordinate pullbacks. The retained tensor theorem is transported through
the canonical affine-over-Spec-Gamma isomorphisms, then through the actual
group-product comparison and an index permutation. The resulting kernel
equality is schematic. No product parabolic, dual datum, ordinary comparison
or inverse Frobenius is a premise or a conclusion. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalImageProductR58

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable (k : Type) [Field k]

private instance coordinatesAlgebra (X : Over (Spec (CommRingCat.of k))) [IsAffine X.left] :
    Algebra k Γ(X.left, ⊤) := by
  letI : X.left.Over (Spec (CommRingCat.of k)) := OverClass.fromOver X
  exact AlgebraicGeometry.instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfOverSpecOfIsAffine
    (R := CommRingCat.of k) (X := X.left)

private def coordinates (X : Over (Spec (CommRingCat.of k))) [IsAffine X.left] :
    (CommAlgCat k)ᵒᵖ := op (CommAlgCat.of k Γ(X.left, ⊤))

private def coordinatesIso (X : Over (Spec (CommRingCat.of k))) [IsAffine X.left] :
    X ≅ (algSpec (CommRingCat.of k)).obj (coordinates k X) := by
  letI : X.left.Over (Spec (CommRingCat.of k)) := OverClass.fromOver X
  letI : X.left.isoSpec.hom.IsOver (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.instIsOverHomSchemeIsoSpecSpec (R := CommRingCat.of k) (X := X.left)
  exact X.left.isoSpec.asOver (Spec (CommRingCat.of k))

private def coordinatesMap {X Y : Over (Spec (CommRingCat.of k))}
    [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y) :
    coordinates k X ⟶ coordinates k Y :=
  algSpec.fullyFaithful.preimage
    ((coordinatesIso k X).inv ≫ f ≫ (coordinatesIso k Y).hom)

private theorem coordinatesMap_ring {X Y : Over (Spec (CommRingCat.of k))}
    [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y) :
    CommRingCat.ofHom (coordinatesMap k f).unop.hom.toRingHom = f.left.appTop := by
  apply Spec.map_injective
  have hs := congrArg (fun a => a.left)
    (algSpec.fullyFaithful.map_preimage
      ((coordinatesIso k X).inv ≫ f ≫ (coordinatesIso k Y).hom))
  change Spec.map (CommRingCat.ofHom (coordinatesMap k f).unop.hom.toRingHom) =
    X.left.isoSpec.inv ≫ f.left ≫ Y.left.isoSpec.hom at hs
  rw [hs, ← Scheme.isoSpec_hom_naturality f.left, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]
  rfl

private theorem coordinatesMap_injective {X Y : Over (Spec (CommRingCat.of k))}
    [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y)
    (hf : Function.Injective f.left.appTop) :
    Function.Injective (coordinatesMap k f).unop.hom := by
  intro x y hxy
  apply hf
  have hx := congrArg (fun a => a x) (coordinatesMap_ring k f)
  have hy := congrArg (fun a => a y) (coordinatesMap_ring k f)
  exact hx.symm.trans (hxy.trans hy)

private theorem iso_appTop_injective {X Y : Scheme} (f : X ⟶ Y) [IsIso f] :
    Function.Injective f.appTop := by
  letI : IsIso (AlgebraicGeometry.Scheme.Γ.map f.op) :=
    Functor.map_isIso AlgebraicGeometry.Scheme.Γ f.op
  exact (ConcreteCategory.bijective_of_isIso (AlgebraicGeometry.Scheme.Γ.map f.op)).1

private theorem affine_product_injective (J : Type) [Fintype J]
    (X Y : J → Over (Spec (CommRingCat.of k)))
    (hX : ∀ j, IsAffine (X j).left) (hY : ∀ j, IsAffine (Y j).left)
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, Function.Injective (f j).left.appTop) :
    Function.Injective (CategoryTheory.Limits.Pi.map f).left.appTop := by
  letI (j : J) : IsAffine (X j).left := hX j
  letI (j : J) : IsAffine (Y j).left := hY j
  let eX := Pi.mapIso (fun j => coordinatesIso k (X j))
  let eY := Pi.mapIso (fun j => coordinatesIso k (Y j))
  let g := fun j => (algSpec (CommRingCat.of k)).map (coordinatesMap k (f j))
  have hcoord (j : J) : (coordinatesIso k (X j)).hom ≫ g j =
      f j ≫ (coordinatesIso k (Y j)).hom := by
    dsimp only [g, coordinatesMap]
    rw [algSpec.fullyFaithful.map_preimage, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hs : eX.hom ≫ CategoryTheory.Limits.Pi.map g =
      CategoryTheory.Limits.Pi.map f ≫ eY.hom := by
    apply Pi.hom_ext
    intro j
    calc
      (eX.hom ≫ CategoryTheory.Limits.Pi.map g) ≫ Pi.π _ j =
          Pi.π X j ≫ ((coordinatesIso k (X j)).hom ≫ g j) := by
        dsimp only [eX]
        simp only [Category.assoc, CategoryTheory.Limits.Pi.map_π,
          Pi.mapIso_hom_π_assoc]
      _ = Pi.π X j ≫ (f j ≫ (coordinatesIso k (Y j)).hom) :=
        congrArg (fun a => Pi.π X j ≫ a) (hcoord j)
      _ = (CategoryTheory.Limits.Pi.map f ≫ eY.hom) ≫ Pi.π _ j := by
        dsimp only [eY]
        simp only [Category.assoc, Pi.mapIso_hom_π,
          CategoryTheory.Limits.Pi.map_π_assoc]
  have he : CategoryTheory.Limits.Pi.map f =
      eX.hom ≫ CategoryTheory.Limits.Pi.map g ≫ eY.inv := by
    rw [← Category.assoc, hs]
    simp only [Category.assoc, eY.hom_inv_id, Category.comp_id]
  have hg : Function.Injective (CategoryTheory.Limits.Pi.map g).left.appTop :=
    AffineFiniteProductInjectionR8.specProduct_appTop_injective k J
      (fun j => coordinates k (X j)) (fun j => coordinates k (Y j))
      (fun j => coordinatesMap k (f j))
      (fun j => coordinatesMap_injective k (f j) (hf j))
  letI : IsIso eX.hom.left := by
    change IsIso ((Over.forget _).mapIso eX).hom
    infer_instance
  letI : IsIso eY.inv.left := by
    change IsIso ((Over.forget _).mapIso eY).inv
    infer_instance
  rw [he]
  exact (iso_appTop_injective eX.hom.left).comp
    (hg.comp (iso_appTop_injective eY.inv.left))

private theorem group_product_injective (J : Type) [Fintype J]
    (G H : J → Grp (Over (Spec (CommRingCat.of k))))
    (hG : ∀ j, IsAffine (G j).X.left) (hH : ∀ j, IsAffine (H j).X.left)
    (f : ∀ j, G j ⟶ H j) (hf : ∀ j, Function.Injective (f j).hom.hom.left.appTop) :
    Function.Injective
      (HomogeneousQuotientFiniteProductR8.inclusion k J H G f).hom.hom.left.appTop := by
  let eG := GroupSchemeFiniteProductGeometryR8.overIso k J G
  let eH := GroupSchemeFiniteProductGeometryR8.overIso k J H
  have hs := GroupSchemeFiniteProductGeometryR8.inclusion_comparison k J H G f
  change (HomogeneousQuotientFiniteProductR8.inclusion k J H G f).hom.hom ≫ eH.hom =
    eG.hom ≫ CategoryTheory.Limits.Pi.map (fun j => (f j).hom.hom) at hs
  have he : (HomogeneousQuotientFiniteProductR8.inclusion k J H G f).hom.hom =
      eG.hom ≫ CategoryTheory.Limits.Pi.map (fun j => (f j).hom.hom) ≫ eH.inv := by
    rw [← Category.assoc, ← hs]
    simp only [Category.assoc, eH.hom_inv_id, Category.comp_id]
  letI : IsIso eG.hom.left := by
    change IsIso ((Over.forget _).mapIso eG).hom
    infer_instance
  letI : IsIso eH.inv.left := by
    change IsIso ((Over.forget _).mapIso eH).inv
    infer_instance
  have hi := affine_product_injective k J (fun j => (G j).X)
    (fun j => (H j).X) hG hH (fun j => (f j).hom.hom) hf
  have he' := congrArg (fun a => a.left) he
  change (HomogeneousQuotientFiniteProductR8.inclusion k J H G f).hom.hom.left =
    eG.hom.left ≫ (CategoryTheory.Limits.Pi.map (fun j => (f j).hom.hom)).left ≫
      eH.inv.left at he'
  rw [he']
  exact (iso_appTop_injective eG.hom.left).comp
    (hi.comp (iso_appTop_injective eH.inv.left))

open EvenDTrialityVaryingImagesR55
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8

private theorem image_affine (D : Data k) (n : ℕ) : IsAffine (image D n).J.X.left := by
  letI := D.haff
  letI := (image D n).closed
  exact isAffine_of_isAffineHom (image D n).j.hom.hom.left

/-- Actual permuted products of positive-image transitions, including the
constant and varying degree families, have injective coordinate pullback. -/
theorem transition_product_coordinates (D : Data k) (J : Type) [Fintype J]
    (e : Equiv.Perm J) (n : J → ℕ) :
    Function.Injective
      (groupMap k J (fun j => (image D (n j)).J)
        (fun j => (image D (n (e j)+1)).J) e
        (fun j => transition D (n (e j)))).hom.hom.left.appTop := by
  let G := fun j => (image D (n j)).J
  let H := fun j => (image D (n (e j)+1)).J
  let f := fun j => transition D (n (e j))
  have he : groupMap k J G H e f = (Pi.reindex e G).inv ≫
      inclusion k J H (fun j => G (e j)) f := by
    apply Pi.hom_ext
    intro j
    rw [groupMap_projection, Category.assoc, inclusion_projection,
      ← Category.assoc]
    exact congrArg (fun a => a ≫ f j) (Pi.reindex_inv_π e G j).symm
  have hi := group_product_injective k J (fun j => G (e j)) H
    (fun j => image_affine k D (n (e j)))
    (fun j => image_affine k D (n (e j)+1)) f
    (fun j => EvenDOriginalImageTransitionsR58.transition_coordinate_injective D (n (e j)))
  letI : IsIso (Pi.reindex e G).inv.hom.hom.left := by
    change IsIso (((Grp.forget (Over (Spec (CommRingCat.of k)))) ⋙
      Over.forget _).mapIso (Pi.reindex e G)).inv
    infer_instance
  change Function.Injective (groupMap k J G H e f).hom.hom.left.appTop
  rw [he]
  exact (iso_appTop_injective (Pi.reindex e G).inv.hom.hom.left).comp hi

/-- The same product target is the schematic image of the original product
inclusion followed by the positive coordinate word. -/
theorem transition_product_imageIdeal (D : Data k) (J : Type) [Fintype J]
    (e : Equiv.Perm J) (n : J → ℕ) :
    (inclusion k J (fun _ => D.G) (fun j => (image D (n j)).J)
        (fun j => (image D (n j)).j) ≫
      groupMap k J (fun _ => D.G) (fun _ => D.G) e (fun _ => D.psi)).hom.hom.left.ker =
    (inclusion k J (fun _ => D.G) (fun j => (image D (n (e j)+1)).J)
      (fun j => (image D (n (e j)+1)).j)).hom.hom.left.ker := by
  letI := GroupSchemeFiniteProductGeometryR8.isAffine k J (fun _ => D.G) (fun _ => D.haff)
  have hs := inclusion_square k J (fun _ => D.G) (fun j => (image D (n j)).J)
    (fun _ => D.G) (fun j => (image D (n (e j)+1)).J)
    (fun j => (image D (n j)).j) (fun j => (image D (n (e j)+1)).j)
    e (fun _ => D.psi) (fun j => transition D (n (e j)))
    (fun j => transition_square D (n (e j)))
  rw [hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (transition_product_coordinates k D J e n)

end Feit.EvenDOriginalImageProductR58
