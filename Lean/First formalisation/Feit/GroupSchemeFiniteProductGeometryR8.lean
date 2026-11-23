import Feit.OverFiniteProductGeometryR8
import Feit.HomogeneousQuotientFiniteProductR8
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Geometry of the actual finite product of group schemes. The forgetful
comparison is an actual isomorphism, and the closed inclusion is exactly the
product inclusion used by the existing homogeneous-quotient interface.
Empty finite families are included: their product is the terminal group. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GroupSchemeFiniteProductGeometryR8
variable (k J : Type) [Field k] [Fintype J]
variable (G H : J → Grp (Over (Spec (CommRingCat.of k))))

def overIso : (∏ᶜ G).X ≅ ∏ᶜ (fun j => (G j).X) :=
  asIso (piComparison (Grp.forget (Over (Spec (CommRingCat.of k)))) G)

local instance overHomIsIso : IsIso (overIso k J G).hom.left := by
  change IsIso ((Over.forget (Spec (CommRingCat.of k))).mapIso (overIso k J G)).hom
  infer_instance

local instance overInvIsIso : IsIso (overIso k J G).inv.left := by
  change IsIso ((Over.forget (Spec (CommRingCat.of k))).mapIso (overIso k J G)).inv
  infer_instance

theorem overIso_projection (j : J) :
    (overIso k J G).hom ≫ Pi.π (fun j => (G j).X) j = (Pi.π G j).hom.hom :=
  piComparison_comp_π (Grp.forget (Over (Spec (CommRingCat.of k)))) G j

theorem structure_hom : (∏ᶜ G).X.hom =
    (overIso k J G).hom.left ≫ (∏ᶜ fun j => (G j).X).hom :=
  (overIso k J G).hom.w.symm

def emptyOverIso [IsEmpty J] : (∏ᶜ G).X ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  overIso k J G ≪≫
    FiniteProductMorphismPropertyR8.emptyIso (fun j => (G j).X)
      (fun _ : J => Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≪≫
    OverFiniteProductGeometryR8.constantTerminalIso (Spec (CommRingCat.of k)) J

def emptySchemeIso [IsEmpty J] : (∏ᶜ G).X.left ≅ Spec (CommRingCat.of k) :=
  (Over.forget (Spec (CommRingCat.of k))).mapIso (emptyOverIso k J G)

theorem emptySchemeIso_hom [IsEmpty J] :
    (emptySchemeIso k J G).hom = (∏ᶜ G).X.hom := by
  change (emptyOverIso k J G).hom.left = (∏ᶜ G).X.hom
  simpa using (emptyOverIso k J G).hom.w

theorem isAffine (hG : ∀ j, IsAffine (G j).X.left) : IsAffine (∏ᶜ G).X.left := by
  letI := OverFiniteProductGeometryR8.isAffine (Spec (CommRingCat.of k)) J
    (fun j => (G j).X) inferInstance hG
  exact isAffine_of_isAffineHom (overIso k J G).hom.left

theorem locallyOfFiniteType (hG : ∀ j, LocallyOfFiniteType (G j).X.hom) :
    LocallyOfFiniteType (∏ᶜ G).X.hom := by
  letI := OverFiniteProductGeometryR8.locallyOfFiniteType (Spec (CommRingCat.of k)) J
    (fun j => (G j).X) hG
  rw [structure_hom]
  infer_instance

theorem quasiCompact (hG : ∀ j, QuasiCompact (G j).X.hom) :
    QuasiCompact (∏ᶜ G).X.hom := by
  letI := OverFiniteProductGeometryR8.quasiCompact (Spec (CommRingCat.of k)) J
    (fun j => (G j).X) hG
  rw [structure_hom]
  infer_instance

variable (i : ∀ j, H j ⟶ G j)

theorem inclusion_comparison :
    (HomogeneousQuotientFiniteProductR8.inclusion k J G H i).hom.hom ≫
        (overIso k J G).hom =
      (overIso k J H).hom ≫ CategoryTheory.Limits.Pi.map (fun j => (i j).hom.hom) := by
  apply Pi.hom_ext
  intro j
  calc
    _ = (HomogeneousQuotientFiniteProductR8.inclusion k J G H i ≫ Pi.π G j).hom.hom := by
      rw [Category.assoc, overIso_projection]
      rfl
    _ = (Pi.π H j ≫ i j).hom.hom :=
      congrArg (fun a => a.hom.hom)
        (HomogeneousQuotientFiniteProductR8.inclusion_projection k J G H i j)
    _ = _ := by
      rw [Category.assoc, CategoryTheory.Limits.Pi.map_π, ← Category.assoc,
        overIso_projection]
      rfl

theorem inclusion_isClosedImmersion (hi : ∀ j, IsClosedImmersion (i j).hom.hom.left) :
    IsClosedImmersion
      (HomogeneousQuotientFiniteProductR8.inclusion k J G H i).hom.hom.left := by
  letI := OverFiniteProductGeometryR8.map_isClosedImmersion
    (Spec (CommRingCat.of k)) J (fun j => (H j).X) (fun j => (G j).X)
    (fun j => (i j).hom.hom) hi
  have he : (HomogeneousQuotientFiniteProductR8.inclusion k J G H i).hom.hom =
      (overIso k J H).hom ≫ CategoryTheory.Limits.Pi.map (fun j => (i j).hom.hom) ≫
        (overIso k J G).inv := by
    rw [← Category.assoc, ← inclusion_comparison]
    simp
  have he' := congrArg (fun f => f.left) he
  change (HomogeneousQuotientFiniteProductR8.inclusion k J G H i).hom.hom.left =
    (overIso k J H).hom.left ≫ (CategoryTheory.Limits.Pi.map (fun j => (i j).hom.hom)).left ≫
      (overIso k J G).inv.left at he'
  rw [he']
  infer_instance

end Feit.GroupSchemeFiniteProductGeometryR8
