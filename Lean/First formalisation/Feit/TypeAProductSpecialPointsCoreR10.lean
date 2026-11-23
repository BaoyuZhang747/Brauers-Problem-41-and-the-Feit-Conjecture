import Feit.GroupSchemeProductFactorizationR8
import Feit.AlgebraicSchemeBasePointsR8
import Feit.SpecialLinearAmbientSchemeR6
import Feit.GeneralLinearDeterminantQuotientR3

/-! Canonical product group-scheme points and actual determinant-one matrix
coordinates. Every map is induced by a product projection or the existing
represented SL point equivalence; no fixed-point identification is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductSpecialPointsR10
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8
open GroupSchemeFiniteProductGeometryR8
variable (L J : Type) [Field L] [Fintype J]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

variable (G : J → Grp (Over (Spec (CommRingCat.of L))))

def assemble (x : ∀j,base L ⟶ (G j).X) : base L ⟶ (∏ᶜ G).X :=
  Pi.lift x ≫ (overIso L J G).inv

theorem assemble_projection (x : ∀j,base L ⟶ (G j).X) (j : J) :
    pointProjection L J G j (assemble L J G x)=x j := by
  change (Pi.lift x ≫ (overIso L J G).inv) ≫ (Pi.π G j).hom.hom=x j
  rw [←overIso_projection L J G j]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Pi.lift_π]

def productEquiv : (base L ⟶ (∏ᶜ G).X) ≃* (∀j,base L ⟶ (G j).X) where
  toFun x j := pointProjection L J G j x
  invFun := assemble L J G
  left_inv x := by
    apply underlying_hom_ext L J G
    intro j
    exact assemble_projection L J G _ j
  right_inv x := funext (assemble_projection L J G x)
  map_mul' x y := funext (fun j=>(pointProjection L J G j).map_mul x y)

theorem productEquiv_coordinate (x : base L ⟶ (∏ᶜ G).X) (j : J) :
    productEquiv L J G x j=pointProjection L J G j x := rfl

variable (I : Type) [Fintype I] [DecidableEq I]

abbrev specialScheme := SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

def specialPointEquiv : (base L ⟶ (specialScheme L I).X) ≃* SpecialLinearGroup I L :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L (specialScheme L I)).symm.trans
    (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I (CommAlgCat.of L L))

def determinantTuples : Subgroup (J → GeneralLinearGroup I L) :=
  Subgroup.pi Set.univ (fun _=>(GeneralLinearGroup.det : GeneralLinearGroup I L→*Lˣ).ker)

theorem mem_determinantTuples (g : J → GeneralLinearGroup I L) :
    g∈determinantTuples L J I ↔ ∀j,GeneralLinearGroup.det (g j)=1 := by
  change (∀j,j∈(Set.univ : Set J)→GeneralLinearGroup.det (g j)=1) ↔ _
  simp only [Set.mem_univ,forall_const]

def specialTupleEquiv : (J → SpecialLinearGroup I L) ≃* determinantTuples L J I where
  toFun g := ⟨fun j=>SpecialLinearGroup.toGL (g j),
    (mem_determinantTuples L J I _).mpr
      (fun j=>GeneralLinearDeterminantQuotientR3.determinant_toGL L I (g j))⟩
  invFun g j := ⟨(g.val j).val,congrArg Units.val
    ((mem_determinantTuples L J I g.val).mp g.property j)⟩
  left_inv g := funext (fun j=>Subtype.ext rfl)
  right_inv g := Subtype.ext (funext (fun j=>Units.ext rfl))
  map_mul' g h := Subtype.ext (funext (fun j=>map_mul SpecialLinearGroup.toGL (g j) (h j)))


theorem specialTupleEquiv_coordinate (g : J → SpecialLinearGroup I L) (j : J) :
    (specialTupleEquiv L J I g).val j=SpecialLinearGroup.toGL (g j) := rfl

end Feit.TypeAProductSpecialPointsR10
