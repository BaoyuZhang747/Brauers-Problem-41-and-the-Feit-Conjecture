import Feit.SpecialLinearTriangularSemidirectR7
import Feit.SpecialLinearStrictPolynomialSchemeR8
import Feit.AlgebraicSchemeOrbitMapR8

/-! A literal rational point of the represented diagonal Levi induces an
actual automorphism of the strict subgroup scheme. The ambient conjugation
square is proved from the existing all-ring matrix action and representability;
there is no normalizer or action-comparison premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictLeviNormalizationR8
open SpecialLinearWeightBlocksR6 SpecialLinearWeightedTriangularR6
open SpecialLinearStrictEntriesR6 AlgebraicSchemeActionR8 AlgebraicSchemeOrbitMapR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance strictCommRing : CommRing (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelCommRing K I w
local instance strictAlgebra : Algebra K (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelAlgebra K I w

local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup K I w
local notation "Z" => SpecialLinearCentralizerSchemeR6.specialGroup K I w

def leviPoint (b : base K ⟶ (Z).X) (A : CommAlgCat.{u} K) : specialCentralizer I w A :=
  SpecialLinearCentralizerSchemeR6.pointEquiv K I w A
    (baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ b)

theorem leviPoint_natural (b : base K ⟶ (Z).X) (A B : CommAlgCat.{u} K) (f : A ⟶ B) :
    specialMap I w f.hom.toRingHom (leviPoint K I w b A)=leviPoint K I w b B := by
  rw [leviPoint,←SpecialLinearCentralizerSchemeR6.pointEquiv_comp]
  simp only [Category.assoc,baseMap_natural_assoc,leviPoint]

theorem leviPoint_inv (b : base K ⟶ (Z).X) (A : CommAlgCat.{u} K) :
    leviPoint K I w b⁻¹ A=(leviPoint K I w b A)⁻¹ := by
  simp only [leviPoint,GrpObj.comp_inv,map_inv]

def onPoints (b : base K ⟶ (Z).X) (A : Type u) [CommRing A] [Algebra K A] :
    MulAut (strictKernel I w A) :=
  SpecialLinearTriangularSemidirectR7.action I w A
    (leviPoint K I w b (CommAlgCat.of K A))

theorem onPoints_natural (b : base K ⟶ (Z).X)
    (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (g : strictKernel I w A) :
    kernelMap I w f.toRingHom (onPoints K I w b A g)=
      onPoints K I w b B (kernelMap I w f.toRingHom g) := by
  have hh := DFunLike.congr_fun (SpecialLinearTriangularSemidirectR7.action_natural
    I w f.toRingHom (leviPoint K I w b (CommAlgCat.of K A))) g
  change kernelMap I w f.toRingHom (onPoints K I w b A g)=
    SpecialLinearTriangularSemidirectR7.action I w B
      (specialMap I w f.toRingHom (leviPoint K I w b (CommAlgCat.of K A)))
      (kernelMap I w f.toRingHom g) at hh
  have hb : specialMap I w f.toRingHom (leviPoint K I w b (CommAlgCat.of K A))=
      leviPoint K I w b (CommAlgCat.of K B) :=
    leviPoint_natural K I w b _ _ (CommAlgCat.ofHom f)
  exact hh.trans (congrArg (fun c : specialCentralizer I w B=>
    SpecialLinearTriangularSemidirectR7.action I w B c (kernelMap I w f.toRingHom g)) hb)

theorem onPoints_inverse (b : base K ⟶ (Z).X)
    (A : Type u) [CommRing A] [Algebra K A] (g : strictKernel I w A) :
    onPoints K I w b⁻¹ A (onPoints K I w b A g)=g := by
  unfold onPoints
  rw [leviPoint_inv,map_inv]
  exact MulEquiv.symm_apply_apply _ g

def schemeMap (b : base K ⟶ (Z).X) : U ⟶ U :=
  SpecialLinearStrictNaturalMapR8.schemeMap K I w w
    (fun A _ _=>(onPoints K I w b A).toMonoidHom)
    (fun A B _ _ _ _ f g=>onPoints_natural K I w b A B f g)

theorem schemeMap_point (b : base K ⟶ (Z).X) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (U).X) :
    SpecialLinearStrictSchemeR6.pointEquiv K I w A (x ≫ (schemeMap K I w b).hom.hom)=
      onPoints K I w b A (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) :=
  SpecialLinearStrictNaturalMapR8.schemeMap_point K I w w _ _ A x

theorem schemeMap_comp_inverse (b : base K ⟶ (Z).X) :
    schemeMap K I w b ≫ schemeMap K I w b⁻¹=𝟙 U := by
  apply Grp.hom_ext
  apply (SpecialLinearStrictSchemeR6.pointEquiv K I w
    (CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w))).injective
  have hh (A : CommAlgCat.{u} K)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (U).X) :
      SpecialLinearStrictSchemeR6.pointEquiv K I w A
        (x ≫ (schemeMap K I w b ≫ schemeMap K I w b⁻¹).hom.hom)=
        SpecialLinearStrictSchemeR6.pointEquiv K I w A x := by
    simp only [Grp.comp_hom_hom,←Category.assoc]
    rw [schemeMap_point,schemeMap_point]
    exact onPoints_inverse K I w b A _
  let A := CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w)
  have h0 := hh A (𝟙 (U).X)
  have hl := congrArg (SpecialLinearStrictSchemeR6.pointEquiv K I w A)
    (Category.id_comp (schemeMap K I w b ≫ schemeMap K I w b⁻¹).hom.hom)
  exact hl.symm.trans h0

def automorphism (b : base K ⟶ (Z).X) : CategoryTheory.Aut U where
  hom := schemeMap K I w b
  inv := schemeMap K I w b⁻¹
  hom_inv_id := schemeMap_comp_inverse K I w b
  inv_hom_id := by simpa only [inv_inv] using schemeMap_comp_inverse K I w b⁻¹

def ambientPoint (b : base K ⟶ (Z).X) : base K ⟶
    (SpecialLinearStrictAlgebraicR8.ambientGroup K I).X :=
  b ≫ (SpecialLinearAmbientSchemeR6.ambientInclusion K I w).hom.hom

theorem ambientPoint_base (b : base K ⟶ (Z).X) (A : CommAlgCat.{u} K) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ ambientPoint K I w b)=
      (leviPoint K I w b A).val := by
  rw [ambientPoint,←Category.assoc,SpecialLinearAmbientSchemeR6.ambientPointEquiv_inclusion]
  rfl

theorem conjugation_point (b : base K ⟶ (Z).X) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (U).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      ((x ≫ (schemeMap K I w b).hom.hom) ≫
        (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom)=
      (leviPoint K I w b A).val *
        SpecialLinearStrictPolynomialR8.underlying I w A
          (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) *
        (leviPoint K I w b A).val⁻¹ := by
  rw [SpecialLinearStrictPolynomialSchemeR8.inclusion_point,schemeMap_point]
  exact congrArg (fun g : specialTriangularGroup I w A=>g.val)
    (SpecialLinearTriangularSemidirectR7.action_val I w A
      (leviPoint K I w b A) (SpecialLinearStrictSchemeR6.pointEquiv K I w A x))

theorem conjugation_test (b : base K ⟶ (Z).X) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (U).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ ((schemeMap K I w b).hom.hom ≫
        (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom))=
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ ((baseMap K (U).X ≫ ambientPoint K I w b) *
        (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom *
        (baseMap K (U).X ≫ ambientPoint K I w b)⁻¹)) := by
  rw [←Category.assoc,conjugation_point]
  simp only [MonObj.comp_mul,GrpObj.comp_inv,baseMap_natural_assoc,map_mul,map_inv]
  rw [ambientPoint_base,SpecialLinearStrictPolynomialSchemeR8.inclusion_point]

theorem conjugation_square (b : base K ⟶ (Z).X) :
    (automorphism K I w b).hom.hom.hom ≫
      (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom=
    (baseMap K (U).X ≫ ambientPoint K I w b) *
      (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom *
      (baseMap K (U).X ≫ ambientPoint K I w b)⁻¹ := by
  change (schemeMap K I w b).hom.hom ≫
      (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom=
    (baseMap K (U).X ≫ ambientPoint K I w b) *
      (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom *
      (baseMap K (U).X ≫ ambientPoint K I w b)⁻¹
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I
    (CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w))).injective
  let A := CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w)
  have h0 := conjugation_test K I w b A (𝟙 (U).X)
  have hl := congrArg (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A)
    (Category.id_comp ((schemeMap K I w b).hom.hom ≫
      (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom))
  have hr := congrArg (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A)
    (Category.id_comp ((baseMap K (U).X ≫ ambientPoint K I w b) *
      (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom *
      (baseMap K (U).X ≫ ambientPoint K I w b)⁻¹))
  exact hl.symm.trans (h0.trans hr)

end Feit.SpecialLinearStrictLeviNormalizationR8
