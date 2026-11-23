import Feit.IntegralLineTwist
import Feit.IntegralRepresentationScalarExtension

/-! Literal representation equivalences for iterated integral/residue scalar
extension. These tensor maps identify reducing to a residue field and then
extending that field with direct reduction into the larger field. No assertion
that field extension preserves each Jordan–Hölder multiplicity is made. -/

noncomputable section
namespace Feit.IntegralReduction

open scoped TensorProduct

variable {O k E G M : Type*} [CommRing O] [CommRing k] [CommRing E]
  [Algebra O k] [Algebra O E] [Algebra k E] [IsScalarTower O k E]
  [Group G] [AddCommGroup M] [Module O M]

/-- Iterated reduction and direct reduction have literally equivalent group actions. -/
def baseChangeTowerEquiv (ρ : Representation O G M) :
    Representation.Equiv (baseChange (k := E) (baseChange (k := k) ρ))
      (baseChange (k := E) ρ) := by
  refine Representation.Equiv.mk
    (TensorProduct.AlgebraTensorModule.cancelBaseChange O k E E M) ?_
  intro g
  apply LinearMap.ext
  intro x
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange O k E E M)
      (baseChange (k := E) (baseChange (k := k) ρ) g x) =
    baseChange (k := E) ρ g
      (TensorProduct.AlgebraTensorModule.cancelBaseChange O k E E M x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a m =>
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul b m => rfl
      | add x y hx hy => simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy

@[simp] theorem baseChangeTowerEquiv_tmul (ρ : Representation O G M) (a : E) (b : k) (m : M) :
    baseChangeTowerEquiv ρ (a ⊗ₜ[k] (b ⊗ₜ[O] m)) = (b • a) ⊗ₜ[O] m := rfl

/-- Reduction of a line through a coefficient tower agrees with its direct reduction. -/
theorem mapUnitLine_trans (ℓ : G →* Oˣ) :
    mapUnitLine (k := E) (mapUnitLine (k := k) ℓ) = mapUnitLine (k := E) ℓ := by
  ext g
  change algebraMap k E (algebraMap O k (ℓ g : O)) = algebraMap O E (ℓ g : O)
  exact (IsScalarTower.algebraMap_apply O k E (ℓ g : O)).symm

end Feit.IntegralReduction
