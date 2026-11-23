import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.FiniteLength

/-! Literal subgroup restriction agrees with restriction of the actual group
algebra module along its inclusion. Both module actions are constructed. -/

noncomputable section
namespace Feit.RepresentationRestrictionScalars

variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]
  (N : Subgroup G) (σ : Representation K G W)

def inclusion : MonoidAlgebra K N →+* MonoidAlgebra K G :=
  MonoidAlgebra.mapDomainRingHom K N.subtype

instance groupRingModule : Module (MonoidAlgebra K N) (MonoidAlgebra K G) :=
  Module.compHom _ (inclusion (K := K) N)

@[nolint unusedArguments]
def Restricted (_N : Subgroup G) (σ : Representation K G W) := σ.asModule
  deriving AddCommGroup, Module K, Module (MonoidAlgebra K G)

instance : Module (MonoidAlgebra K N) (Restricted N σ) :=
  Module.compHom σ.asModule (inclusion (K := K) N)

instance : IsScalarTower (MonoidAlgebra K N) (MonoidAlgebra K G) (Restricted N σ) where
  smul_assoc r a x := by
    change (inclusion N r * a) • (x : σ.asModule) = inclusion N r • (a • x)
    exact mul_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
def restrictionEquiv : Restricted N σ ≃ₗ[MonoidAlgebra K N]
    (Representation.asModule (σ.comp N.subtype)) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs =>
      simpa only [id_eq, RingHom.id_apply, add_smul] using congrArg₂ (· + ·) hr hs
    | single n a =>
      change σ.asAlgebraHom (inclusion N (MonoidAlgebra.single n a)) x =
        Representation.asAlgebraHom (σ.comp N.subtype) (MonoidAlgebra.single n a) x
      simp [inclusion, MonoidAlgebra.mapDomainRingHom, Representation.asAlgebraHom_single]

instance [FiniteDimensional K W] : IsNoetherian (MonoidAlgebra K N) (Restricted N σ) := by
  let : IsNoetherian (MonoidAlgebra K N) (Representation.asModule (σ.comp N.subtype)) :=
    isNoetherian_of_tower K inferInstance
  exact isNoetherian_of_linearEquiv (restrictionEquiv N σ).symm

instance [FiniteDimensional K W] : IsArtinian (MonoidAlgebra K N) (Restricted N σ) := by
  let : IsArtinian (MonoidAlgebra K N) (Representation.asModule (σ.comp N.subtype)) :=
    isArtinian_of_tower K inferInstance
  exact (restrictionEquiv N σ).isArtinian_iff.mpr inferInstance

def ambientEquiv : Restricted N σ ≃ₗ[MonoidAlgebra K G] σ.asModule :=
  LinearEquiv.refl _ _

instance [FiniteDimensional K W] : IsNoetherian (MonoidAlgebra K G) (Restricted N σ) := by
  let : IsNoetherian (MonoidAlgebra K G) σ.asModule := isNoetherian_of_tower K inferInstance
  exact isNoetherian_of_linearEquiv (ambientEquiv N σ).symm

instance [FiniteDimensional K W] : IsArtinian (MonoidAlgebra K G) (Restricted N σ) := by
  let : IsArtinian (MonoidAlgebra K G) σ.asModule := isArtinian_of_tower K inferInstance
  exact (ambientEquiv N σ).isArtinian_iff.mpr inferInstance

end Feit.RepresentationRestrictionScalars
