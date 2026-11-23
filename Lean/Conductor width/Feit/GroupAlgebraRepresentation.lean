import Feit.RepresentationRestrictionScalars
import Mathlib.RepresentationTheory.Irreducible

/-! Actual representations on group-algebra modules and their literal
normal restrictions. In particular this constructs representations on the
actual quotients occurring in a composition series. -/

noncomputable section
namespace Feit.GroupAlgebraRepresentation

open RepresentationRestrictionScalars

variable {K G M : Type*} [Field K] [Group G] [AddCommGroup M]
  [Module K M] [Module (MonoidAlgebra K G) M]
  [IsScalarTower K (MonoidAlgebra K G) M]

abbrev representation := Representation.ofModule' (k := K) (G := G) M

@[simp] theorem asAlgebraHom_eq :
    Representation.asAlgebraHom (representation (K := K) (G := G) (M := M)) =
      Algebra.lsmul K K M := by
  simp [representation, Representation.asAlgebraHom_def, Representation.ofModule']

def moduleEquiv : Representation.asModule (representation (K := K) (G := G) (M := M))
    ≃ₗ[MonoidAlgebra K G] M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    change (Representation.asModuleEquiv (representation (K := K) (G := G) (M := M))) (r • m) = _
    rw [Representation.asModuleEquiv_map_smul]
    rw [asAlgebraHom_eq]
    rfl

instance [IsSimpleModule (MonoidAlgebra K G) M] :
    Representation.IsIrreducible (representation (K := K) (G := G) (M := M)) :=
  (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    ((moduleEquiv (K := K) (G := G) (M := M)).isSimpleModule_iff.mpr inferInstance)

variable (N : Subgroup G) [Module (MonoidAlgebra K N) M]
  [IsScalarTower (MonoidAlgebra K N) (MonoidAlgebra K G) M]

omit [Module K M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem included_smul (r : MonoidAlgebra K N) (m : M) : inclusion N r • m = r • m := by
  have h := smul_assoc r (1 : MonoidAlgebra K G) m
  change (inclusion N r * 1) • m = r • ((1 : MonoidAlgebra K G) • m) at h
  simpa using h

set_option backward.isDefEq.respectTransparency false in
def normalEquiv : Representation.asModule
    ((representation (K := K) (G := G) (M := M)).comp N.subtype) ≃ₗ[MonoidAlgebra K N] M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs =>
      simpa only [id_eq, RingHom.id_apply, add_smul] using congrArg₂ (· + ·) hr hs
    | single n a =>
      change (Representation.asModuleEquiv
        ((representation (K := K) (G := G) (M := M)).comp N.subtype))
        (MonoidAlgebra.single n a • m) = _
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single]
      change a • representation (K := K) (G := G) (M := M) (n : G) m = _
      let x : M := (Representation.asModuleEquiv
        ((representation (K := K) (G := G) (M := M)).comp N.subtype)) m
      have h := congrArg (fun f : Module.End K M => f x)
        (Representation.asAlgebraHom_single
          (representation (K := K) (G := G) (M := M)) (n : G) a)
      rw [asAlgebraHom_eq] at h
      change MonoidAlgebra.single (n : G) a • x = a • representation (K := K) (G := G) (M := M) (n : G) x at h
      change a • representation (K := K) (G := G) (M := M) (n : G) x = MonoidAlgebra.single n a • x
      rw [← h, ← included_smul N (MonoidAlgebra.single n a)]
      simp [inclusion, MonoidAlgebra.mapDomainRingHom]

end Feit.GroupAlgebraRepresentation
