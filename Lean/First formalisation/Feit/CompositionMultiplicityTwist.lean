import Feit.IntegralLineTwist
import Feit.CompositionMultiplicitySemilinear

/-!
# Actual line twists preserve Jordan–Hölder multiplicities

The group-algebra automorphism sends a basis element g to line(g) times g.
The identity on the underlying vector space is then a semilinear equivalence
from the twisted representation module to the original module. Transporting
actual composition series proves simultaneous-twist invariance. No character
identity, semisimplicity, or prescribed coefficient equality is used.
-/

noncomputable section
namespace Feit.CompositionMultiplicityTwist

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u
variable {K G V W : Type u} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def lineAlgHom (ℓ : G →* Kˣ) : MonoidAlgebra K G →ₐ[K] MonoidAlgebra K G :=
  MonoidAlgebra.lift K (MonoidAlgebra K G) G
    { toFun g := MonoidAlgebra.single g (ℓ g : K)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' g h := by simp [MonoidAlgebra.single_mul_single] }

@[simp] theorem lineAlgHom_single (ℓ : G →* Kˣ) (g : G) (a : K) :
    lineAlgHom ℓ (MonoidAlgebra.single g a) = MonoidAlgebra.single g (a * (ℓ g : K)) := by
  simp [lineAlgHom, MonoidAlgebra.lift_single, smul_eq_mul]

theorem lineAlgHom_inverse (ℓ : G →* Kˣ) (a : MonoidAlgebra K G) :
    lineAlgHom ℓ⁻¹ (lineAlgHom ℓ a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a => simp

def lineRingEquiv (ℓ : G →* Kˣ) : MonoidAlgebra K G ≃+* MonoidAlgebra K G where
  __ := (lineAlgHom ℓ).toRingHom
  invFun := lineAlgHom ℓ⁻¹
  left_inv := lineAlgHom_inverse ℓ
  right_inv a := by
    change lineAlgHom ℓ (lineAlgHom ℓ⁻¹ a) = a
    have hi : ℓ⁻¹⁻¹ = ℓ := by ext g; simp
    simpa only [hi] using lineAlgHom_inverse ℓ⁻¹ a

@[simp] theorem lineRingEquiv_single (ℓ : G →* Kˣ) (g : G) (a : K) :
    lineRingEquiv ℓ (MonoidAlgebra.single g a) = MonoidAlgebra.single g (a * (ℓ g : K)) :=
  lineAlgHom_single ℓ g a

/-- The actual underlying identity, semilinear for the line automorphism. -/
def moduleEquiv (ℓ : G →* Kˣ) (ρ : Representation K G V) :
    (IntegralReduction.unitTwist ℓ ρ).asModule
      ≃ₛₗ[RingHomClass.toRingHom (lineRingEquiv ℓ)] ρ.asModule where
  toAddEquiv := (IntegralReduction.unitTwist ℓ ρ).asModuleEquiv.toAddEquiv.trans
    ρ.asModuleEquiv.symm.toAddEquiv
  map_smul' a x := by
    apply ρ.asModuleEquiv.injective
    change (IntegralReduction.unitTwist ℓ ρ).asModuleEquiv (a • x) =
      ρ.asModuleEquiv (lineRingEquiv ℓ a •
        ρ.asModuleEquiv.symm ((IntegralReduction.unitTwist ℓ ρ).asModuleEquiv x))
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
        simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) ha hb
    | single g a =>
        rw [lineRingEquiv_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single]
        exact smul_smul a (ℓ g : K) (ρ g _)

local instance [FiniteDimensional K W] (τ : Representation K G W) :
    IsNoetherian (MonoidAlgebra K G) τ.asModule :=
  isNoetherian_of_tower K (τ.asModuleEquiv.isNoetherian_iff.mpr inferInstance)

local instance [FiniteDimensional K W] (τ : Representation K G W) :
    IsArtinian (MonoidAlgebra K G) τ.asModule :=
  isArtinian_of_tower K (τ.asModuleEquiv.isArtinian_iff.mpr inferInstance)

/-- Literal Jordan–Hölder coefficients are invariant under simultaneous twists. -/
theorem multiplicity_unitTwist [FiniteDimensional K W]
    (ℓ : G →* Kˣ) (ρ : Representation K G V) (τ : Representation K G W) :
    CompositionMultiplicity.multiplicity (R := MonoidAlgebra K G)
        (IntegralReduction.unitTwist ℓ ρ).asModule
        (IntegralReduction.unitTwist ℓ τ).asModule =
      CompositionMultiplicity.multiplicity (R := MonoidAlgebra K G) ρ.asModule τ.asModule := by
  exact CompositionMultiplicity.multiplicity_semilinear (lineRingEquiv ℓ)
    (moduleEquiv ℓ ρ) (moduleEquiv ℓ τ)

end Feit.CompositionMultiplicityTwist
