import Feit.UniversalCentralQuotient
import Feit.UniversalCoverActions
import Feit.CenterQuotientAutomorphisms

/-! The automorphisms of an actual central quotient of a universal perfect
cover are exactly the automorphisms of the centerless base whose unique
lifts preserve the specified kernel. All maps are constructed from the
original cover and surjection. -/
noncomputable section
namespace Feit.UniversalCentralQuotientAutomorphismsR12

universe u
variable {U T S : Type u} [Group U] [Group T] [Group S]
  (C : UniversalPerfectCentralCover U S) (π : U →* T)

def kernelStabilizer : Subgroup (MulAut S) where
  carrier := {a | ∀ u, π (C.automorphismLift a u) = 1 ↔ π u = 1}
  one_mem' := by intro u; simp
  mul_mem' := by
    intro a b ha hb u
    rw [map_mul, MulAut.mul_apply]
    exact (ha _).trans (hb u)
  inv_mem' := by
    intro a ha u
    have h := ha (C.automorphismLift a⁻¹ u)
    simpa only [map_inv, MulAut.apply_inv_self] using h.symm

theorem mem_kernelStabilizer_iff (a : MulAut S) :
    a ∈ kernelStabilizer C π ↔
      π.ker.map (C.automorphismLift a).toMonoidHom = π.ker := by
  constructor
  · intro h
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (h v).mpr hv
    · intro hu
      obtain ⟨v, rfl⟩ := (C.automorphismLift a).surjective u
      exact ⟨v, (h v).mp hu, rfl⟩
  · intro h u
    constructor
    · intro hu
      have hm : C.automorphismLift a u ∈
          π.ker.map (C.automorphismLift a).toMonoidHom := h.symm ▸ hu
      obtain ⟨v, hv, he⟩ := hm
      have hvu : v = u := (C.automorphismLift a).injective he
      change π v = 1 at hv
      simpa only [hvu] using hv
    · intro hu
      have hm : C.automorphismLift a u ∈
          π.ker.map (C.automorphismLift a).toMonoidHom := ⟨u, hu, rfl⟩
      change C.automorphismLift a u ∈ π.ker
      exact h ▸ hm

variable (hS : Subgroup.center S = ⊥) (hπ : Function.Surjective π)
  (hc : π.ker ≤ Subgroup.center U)

theorem quotientProjection_surjective :
    Function.Surjective (C.quotientProjection hS π hπ hc) :=
  C.intermediate_projection_surjective π _ (C.quotientProjection_comp hS π hπ hc)

theorem quotientProjection_kernel :
    (C.quotientProjection hS π hπ hc).ker = Subgroup.center T := by
  apply le_antisymm (C.quotientProjection_central_kernel hS π hπ hc)
  intro t ht
  have hs : C.quotientProjection hS π hπ hc t ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    obtain ⟨v, rfl⟩ := quotientProjection_surjective C π hS hπ hc s
    exact (map_mul _ v t).symm.trans
      ((congrArg (C.quotientProjection hS π hπ hc)
        (Subgroup.mem_center_iff.mp ht v)).trans (map_mul _ t v))
  change C.quotientProjection hS π hπ hc t = 1
  simpa only [hS, Subgroup.mem_bot] using hs

def automorphismHom : MulAut T →* MulAut S :=
  CenterQuotientAutomorphisms.automorphismHom
    (C.quotientProjection hS π hπ hc)
    (quotientProjection_surjective C π hS hπ hc)
    (quotientProjection_kernel C π hS hπ hc)

theorem automorphismHom_projection (a : MulAut T) (t : T) :
    automorphismHom C π hS hπ hc a (C.quotientProjection hS π hπ hc t) =
      C.quotientProjection hS π hπ hc (a t) :=
  CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ a t

theorem automorphismHom_injective :
    Function.Injective (automorphismHom C π hS hπ hc) := by
  letI : Group.IsPerfect U := C.perfect
  letI : Group.IsPerfect T := Group.IsPerfect.ofSurjective (f := π) hπ
  exact CenterQuotientAutomorphisms.automorphismHom_injective _ _ _

theorem lift_automorphismHom (a : MulAut T) :
    C.automorphismLift (automorphismHom C π hS hπ hc a) =
      (C.overCentralQuotient hS π hπ hc).automorphismLift a := by
  have h : ((C.overCentralQuotient hS π hπ hc).automorphismLift a).toMonoidHom =
      C.liftHom (automorphismHom C π hS hπ hc a) := by
    apply C.liftHom_unique
    ext u
    change C.projection ((C.overCentralQuotient hS π hπ hc).automorphismLift a u) =
      automorphismHom C π hS hπ hc a (C.projection u)
    have hd := (C.overCentralQuotient hS π hπ hc).automorphismLift_projection a u
    change π ((C.overCentralQuotient hS π hπ hc).automorphismLift a u) = a (π u) at hd
    calc
      C.projection ((C.overCentralQuotient hS π hπ hc).automorphismLift a u) =
          C.quotientProjection hS π hπ hc
            (π ((C.overCentralQuotient hS π hπ hc).automorphismLift a u)) :=
        (C.quotientProjection_apply hS π hπ hc _).symm
      _ = C.quotientProjection hS π hπ hc (a (π u)) := congrArg _ hd
      _ = automorphismHom C π hS hπ hc a
          (C.quotientProjection hS π hπ hc (π u)) :=
        (automorphismHom_projection C π hS hπ hc a (π u)).symm
      _ = automorphismHom C π hS hπ hc a (C.projection u) :=
        congrArg _ (C.quotientProjection_apply hS π hπ hc u)
  ext u
  exact congrArg (fun f : U →* U => f u) h.symm

theorem automorphismHom_mem (a : MulAut T) :
    automorphismHom C π hS hπ hc a ∈ kernelStabilizer C π := by
  rw [mem_kernelStabilizer_iff, lift_automorphismHom]
  exact (C.overCentralQuotient hS π hπ hc).kernel_map_automorphismLift a

def descendedHom (a : kernelStabilizer C π) : T →* T :=
  π.liftOfSurjective hπ ⟨π.comp (C.automorphismLift a).toMonoidHom,
    fun u hu => (a.property u).mpr hu⟩

theorem descendedHom_projection (a : kernelStabilizer C π) (u : U) :
    descendedHom C π hπ a (π u) = π (C.automorphismLift a u) := by
  simp only [descendedHom, MonoidHom.liftOfSurjective,
    MonoidHom.liftOfRightInverse_comp_apply, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]

def descendedAut (a : kernelStabilizer C π) : MulAut T where
  toFun := descendedHom C π hπ a
  invFun := descendedHom C π hπ a⁻¹
  left_inv t := by
    obtain ⟨u, rfl⟩ := hπ t
    rw [descendedHom_projection, descendedHom_projection]
    change π (C.automorphismLift (a : MulAut S)⁻¹ (C.automorphismLift a u)) = π u
    rw [map_inv, MulAut.inv_apply_self]
  right_inv t := by
    obtain ⟨u, rfl⟩ := hπ t
    rw [descendedHom_projection, descendedHom_projection]
    change π (C.automorphismLift a (C.automorphismLift (a : MulAut S)⁻¹ u)) = π u
    rw [map_inv, MulAut.apply_inv_self]
  map_mul' := (descendedHom C π hπ a).map_mul

theorem automorphismHom_descendedAut (a : kernelStabilizer C π) :
    automorphismHom C π hS hπ hc (descendedAut C π hπ a) = (a : MulAut S) := by
  ext s
  obtain ⟨u, rfl⟩ := C.surjective s
  rw [← C.quotientProjection_apply hS π hπ hc, automorphismHom_projection]
  change C.quotientProjection hS π hπ hc (descendedHom C π hπ a (π u)) = _
  rw [descendedHom_projection, C.quotientProjection_apply, C.automorphismLift_projection,
    C.quotientProjection_apply]

def automorphismEquiv : MulAut T ≃* kernelStabilizer C π :=
  MulEquiv.ofBijective
    ((automorphismHom C π hS hπ hc).codRestrict (kernelStabilizer C π)
      (automorphismHom_mem C π hS hπ hc))
    ⟨fun a b h => automorphismHom_injective C π hS hπ hc (congrArg Subtype.val h),
      fun a => ⟨descendedAut C π hπ a,
        Subtype.ext (automorphismHom_descendedAut C π hS hπ hc a)⟩⟩

include C hS hπ hc in
theorem center_eq_image : Subgroup.center T = (Subgroup.center U).map π := by
  ext t
  constructor
  · intro ht
    obtain ⟨u, rfl⟩ := hπ t
    have hu : C.projection u = 1 := by
      have hq := (quotientProjection_kernel C π hS hπ hc).symm ▸ ht
      simpa only [MonoidHom.mem_ker, C.quotientProjection_apply] using hq
    exact ⟨u, C.central_kernel hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨v, rfl⟩ := hπ t
    exact (map_mul π v u).symm.trans
      ((congrArg π (Subgroup.mem_center_iff.mp hu v)).trans (map_mul π u v))

end Feit.UniversalCentralQuotientAutomorphismsR12
