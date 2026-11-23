import Feit.GroupSchemeInnerEndR12
import Feit.ImportedAlgebraicGeometryAlgClosedBasicR12

/-! Reduced separated finite-type schemes over an algebraically closed field
are detected by their actual field points. Thus centrality of a field point
is equivalent to triviality of its actual group-scheme inner endomorphism.
No trivial-centre or algebraic-centre recognition premise is introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemePointFaithfulnessR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12

variable (k : Type) [Field k] [IsAlgClosed k]

theorem over_hom_ext (X Y : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsReduced X.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (f g : X ⟶ Y) (h : ∀ x : base k ⟶ X, x ≫ f = x ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  haveI : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [f.w]
    infer_instance
  apply AlgebraicGeometry.ext_of_apply_eq Y.hom Set.univ
    isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let p : base k ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
      (pointOfClosedPoint_comp X.hom x hx)
    have hp : p.left ≫ f.left = p.left ≫ g.left :=
      congrArg (fun t : base k ⟶ Y => t.left) (h p)
    have he := congrArg (fun t : Spec (CommRingCat.of k) ⟶ Y.left =>
      t (IsLocalRing.closedPoint k)) hp
    have hp_eval : p.left (IsLocalRing.closedPoint k) = x :=
      pointOfClosedPoint_apply X.hom x hx _
    calc
      f.left x = f.left (p.left (IsLocalRing.closedPoint k)) := congrArg f.left hp_eval.symm
      _ = (p.left ≫ f.left) (IsLocalRing.closedPoint k) :=
        (Scheme.Hom.comp_apply p.left f.left _).symm
      _ = (p.left ≫ g.left) (IsLocalRing.closedPoint k) := he
      _ = g.left (p.left (IsLocalRing.closedPoint k)) := Scheme.Hom.comp_apply p.left g.left _
      _ = g.left x := congrArg g.left hp_eval
  · exact f.w.trans g.w.symm

variable (G : Grp (Over (Spec (CommRingCat.of k))))
  [LocallyOfFiniteType G.X.hom] [IsReduced G.X.left] [IsSeparated G.X.hom]

theorem pointEnd_injective : Function.Injective (pointEnd k (G := G)) := by
  intro f g h
  apply Grp.hom_ext
  apply over_hom_ext k G.X G.X f.hom.hom g.hom.hom
  intro x
  exact congrArg (fun a : (base k ⟶ G.X) →* (base k ⟶ G.X) => a x) h

theorem mem_center_iff_innerEnd_eq_one (z : base k ⟶ G.X) :
    z ∈ Subgroup.center (base k ⟶ G.X) ↔ innerEnd k G z = 1 := by
  constructor
  · intro hz
    apply pointEnd_injective k G
    apply MonoidHom.ext
    intro x
    change pointEnd k (innerEnd k G z) x = x ≫ 𝟙 G.X
    rw [innerEnd_point, Category.comp_id,
      ← Subgroup.mem_center_iff.mp hz x, mul_assoc, mul_inv_cancel, mul_one]
  · intro hz
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hc : z * x * z⁻¹ = x :=
      (innerEnd_point k G z x).symm.trans
        ((congrArg (fun f : End G => pointEnd k f x) hz).trans (Category.comp_id x))
    have he := congrArg (fun q : base k ⟶ G.X => q * z) hc
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using he.symm

end Feit.GroupSchemePointFaithfulnessR12
