import Feit.GroupSchemeImageNormalizerR8
import Feit.GroupSchemeFixedPointActionR8

/-! Actual group-scheme inner endomorphisms, with naturality in End G.
These identities are on the represented group scheme and on every test
scheme; field-point density or a Frobenius inverse is never needed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeInnerEndR12
open AlgebraicSchemeActionR8 GroupSchemeImageNormalizerR8 GroupSchemeFixedPointActionR8

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

def innerEnd : (base k ⟶ G.X) →* End G :=
  (Aut.toEnd G).comp (innerHom k G)

theorem innerEnd_natural (sigma : End G) (b : base k ⟶ G.X) :
    sigma * innerEnd k G b = innerEnd k G (pointEnd k sigma b) * sigma :=
  inner_natural k sigma b

theorem innerEnd_test (b : base k ⟶ G.X)
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X) :
    x ≫ (innerEnd k G b).hom.hom =
      (baseMap k T ≫ b) * x * (baseMap k T ≫ b)⁻¹ :=
  inner_point k G b T x

theorem innerEnd_point (b x : base k ⟶ G.X) :
    pointEnd k (innerEnd k G b) x = b * x * b⁻¹ := by
  change x ≫ (innerEnd k G b).hom.hom = b * x * b⁻¹
  have hbase : baseMap k (base k) = 𝟙 (base k) := by
    apply Over.OverMorphism.ext
    rfl
  simpa only [hbase, Category.id_comp] using innerEnd_test k G b (base k) x

end Feit.GroupSchemeInnerEndR12
