import Feit.IntegralReduction
import Feit.CompositionMultiplicitySemilinear

/-! Compatible coefficient automorphisms act on actual tensor reductions.
The map is literally `a tensor m` to `sigma(a) tensor e(m)`. Actual group
algebra semilinear equivalences then transport composition multiplicities.
No lattice-independence, trace, or detector conclusion is assumed here. -/

noncomputable section
namespace Feit.IntegralReduction

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped TensorProduct

universe u
variable {O k M N : Type u} [CommRing O] [CommRing k] [Algebra O k]
  [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
  (α : O ≃+* O) (β : k ≃+* k)
  (hcompat : ∀ r : O, β (algebraMap O k r) = algebraMap O k (α r))

def residueSemilinearEquiv : k ≃ₛₗ[RingHomClass.toRingHom α] k where
  __ := β.toAddEquiv
  map_smul' r a := by
    change β (r • a) = α r • β a
    simp only [Algebra.smul_def, map_mul, hcompat]

/-- The actual semilinear map on tensor reductions. -/
def baseChangeSemilinearEquiv (e : M ≃ₛₗ[RingHomClass.toRingHom α] N) :
    (k ⊗[O] M) ≃ₛₗ[RingHomClass.toRingHom β] (k ⊗[O] N) where
  __ := (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e).toAddEquiv
  map_smul' a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
        change β (a * b) ⊗ₜ[O] e m = β a • (β b ⊗ₜ[O] e m)
        simp [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy =>
        change (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e) (a • x) =
          β a • (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e) x at hx
        change (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e) (a • y) =
          β a • (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e) y at hy
        change (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e) (a • (x + y)) =
          β a • (TensorProduct.congr (residueSemilinearEquiv α β hcompat) e) (x + y)
        rw [smul_add, map_add, map_add, smul_add, hx, hy]

@[simp] theorem baseChangeSemilinearEquiv_tmul
    (e : M ≃ₛₗ[RingHomClass.toRingHom α] N) (a : k) (m : M) :
    baseChangeSemilinearEquiv α β hcompat e (a ⊗ₜ[O] m) = β a ⊗ₜ[O] e m := rfl

variable {G : Type u} [Group G]

/-- Integral intertwining descends to actual intertwining of the reductions. -/
theorem baseChangeSemilinearEquiv_intertwines
    (ρ : Representation O G M) (τ : Representation O G N)
    (e : M ≃ₛₗ[RingHomClass.toRingHom α] N)
    (he : ∀ g x, e (ρ g x) = τ g (e x)) (g : G) (x : k ⊗[O] M) :
    baseChangeSemilinearEquiv α β hcompat e (baseChange ρ g x) =
      baseChange τ g (baseChangeSemilinearEquiv α β hcompat e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp only [baseChange_tmul, baseChangeSemilinearEquiv_tmul, he]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end Feit.IntegralReduction

namespace Feit.RepresentationSemilinear

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u
variable {k G V W : Type u} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (β : k ≃+* k) (ρ : Representation k G V) (τ : Representation k G W)
  (e : V ≃ₛₗ[RingHomClass.toRingHom β] W)
  (he : ∀ g x, e (ρ g x) = τ g (e x))

/-- The actual coefficient-semilinear intertwiner on group-algebra modules. -/
def moduleEquiv : ρ.asModule ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapRingEquiv G β)]
    τ.asModule where
  toAddEquiv := ρ.asModuleEquiv.toAddEquiv.trans
    (e.toAddEquiv.trans τ.asModuleEquiv.symm.toAddEquiv)
  map_smul' a x := by
    apply τ.asModuleEquiv.injective
    change e (ρ.asModuleEquiv (a • x)) =
      τ.asModuleEquiv (MonoidAlgebra.mapRingEquiv G β a •
        τ.asModuleEquiv.symm (e (ρ.asModuleEquiv x)))
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
        simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) ha hb
    | single g a =>
        rw [MonoidAlgebra.mapRingEquiv_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single]
        exact (e.map_smulₛₗ a _).trans (congrArg (fun z => β a • z) (he g _))

end Feit.RepresentationSemilinear
