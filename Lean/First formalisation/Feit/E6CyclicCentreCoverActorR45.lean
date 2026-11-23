import Feit.E6SameUpperFullActorR44
import Feit.UniversalCentralQuotientAutomorphismsR12
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The final all-cover step in the E6 involution argument. The actual
universal perfect cover and its cyclic centre are precise structural inputs.
Every central quotient kernel is invariant, so the retained quotient lift
constructs the SAME natural actor on that quotient. No lift on N or desired
character stabilizer equivalence is assumed. -/
noncomputable section
namespace Feit.E6CyclicCentreCoverActorR45
open UniversalCentralQuotientAutomorphismsR12
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {U N S A : Type} [Group U] [Group N] [Group S] [Group A]
  (C : UniversalPerfectCentralCover U S) [IsCyclic (Subgroup.center U)]
  (pi : U →* N) (hpi : Function.Surjective pi)
  (hc : pi.ker ≤ Subgroup.center U) (hS : Subgroup.center S = ⊥)

include hc in
/-- Reuse the cyclic power description for the actual central kernel. -/
theorem central_kernel_characteristic : pi.ker.Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro a x hx
  obtain ⟨y, hy, rfl⟩ := hx
  let z : Subgroup.center U := ⟨y, hc hy⟩
  obtain ⟨k, hk⟩ := (MulAut.characteristic (Subgroup.center U) a).toMonoidHom.map_cyclic
  have he : a y = y ^ k := congrArg Subtype.val (hk z)
  change a y ∈ pi.ker
  rw [he]
  exact pi.ker.zpow_mem hy k

include hc in
/-- Every quotient automorphism is allowed: the exact kernel is preserved. -/
theorem kernel_stabilizer_top : kernelStabilizer C pi = ⊤ := by
  apply top_unique
  intro a _
  apply (mem_kernelStabilizer_iff C pi a).mpr
  exact Subgroup.characteristic_iff_map_eq.mp (central_kernel_characteristic pi hc)
    (C.automorphismLift a)

/-- Descend the natural S-action to the SAME specified central quotient N. -/
def lift (j : A →* MulAut S) : A →* MulAut N :=
  (automorphismEquiv C pi hS hpi hc).symm.toMonoidHom.comp
    (j.codRestrict (kernelStabilizer C pi)
      (fun a => (kernel_stabilizer_top C pi hc).symm ▸ Subgroup.mem_top (j a)))

theorem lift_projection (j : A →* MulAut S) (a : A) (n : N) :
    C.quotientProjection hS pi hpi hc (lift C pi hpi hc hS j a n) =
      j a (C.quotientProjection hS pi hpi hc n) := by
  have he : automorphismHom C pi hS hpi hc (lift C pi hpi hc hS j a) = j a := by
    exact congrArg Subtype.val ((automorphismEquiv C pi hS hpi hc).apply_symm_apply
      ⟨j a, (kernel_stabilizer_top C pi hc).symm ▸ Subgroup.mem_top (j a)⟩)
  calc
    C.quotientProjection hS pi hpi hc (lift C pi hpi hc hS j a n) =
        automorphismHom C pi hS hpi hc (lift C pi hpi hc hS j a)
          (C.quotientProjection hS pi hpi hc n) :=
      (automorphismHom_projection C pi hS hpi hc _ n).symm
    _ = j a (C.quotientProjection hS pi hpi hc n) := congrArg (fun b : MulAut S => b _) he

/-- The SAME upper character now supplies the full actor for every central
quotient of the given cyclic-centre universal cover. -/
theorem exists_full_actor
    (chiN : OrdinaryIrreducibleCharacter N) (rho : OrdinaryIrreducibleCharacter S)
    (hinflate : ∀ n, chiN.character n = rho.character (C.quotientProjection hS pi hpi hc n))
    (i : S →* A) (hi : Function.Injective i)
    (j : A →* MulAut S) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, i (j a s) = a * i s * a⁻¹)
    (X : Irr A) (hX : ∀ s, X (i s) = rho.character s)
    (hC : ∀ n : N, MulAut.conj n ∈ chiN.automorphismStabilizer) :
    ∃ e : A ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift C pi hpi hc hS j a) ∧
      i.range.map e.toMonoidHom = innerSubgroup chiN.automorphismStabilizer hC ∧
      ∀ n, e.symm (innerMap chiN.automorphismStabilizer hC n) =
        i (C.quotientProjection hS pi hpi hc n) := by
  letI : Group.IsPerfect U := C.perfect
  letI : Group.IsPerfect N := Group.IsPerfect.ofSurjective (f := pi) hpi
  exact E6SameUpperFullActorR44.exists_full_actor
    (C.quotientProjection hS pi hpi hc)
    (quotientProjection_surjective C pi hS hpi hc)
    (quotientProjection_kernel C pi hS hpi hc) chiN rho hinflate i hi j hj hjsurj hconj
    (lift C pi hpi hc hS j) (lift_projection C pi hpi hc hS j) X hX hC

end Feit.E6CyclicCentreCoverActorR45
