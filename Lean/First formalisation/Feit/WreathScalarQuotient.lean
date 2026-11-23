import Feit.TensorCentralInvariance
import Feit.WreathCentralizer
import Feit.ComponentProducts

/-!
# The exact centralizer after the component scalar quotient

The embedded product of perfect groups is proved perfect. The scalar kernel
lies in its centralizer, and the previously proved perfect-group quotient
theorem then identifies the entire centralizer after quotienting. Together
with the actual wreath centralizer calculation this gives the displayed
`D^d/W` equality in `red:components`, as an equality of subgroup images.
-/

noncomputable section

namespace Feit

open PermutationWreathProduct

variable {I H A : Type*} [Fintype I] [Group H] [Group A]
    (p : A →* Equiv.Perm I)

/-- The actual tuple group maps onto the embedded wreath base subgroup. -/
def toWreathBaseSubgroup (N : Subgroup H) :
    (I → N) →* baseSubgroup (rho := p) N where
  toFun d := ⟨wreathCoordinateHom p N.subtype d, by
    apply (mem_baseSubgroup_iff N _).mpr
    exact ⟨rfl, fun i => (d i).property⟩⟩
  map_one' := Subtype.ext (map_one (wreathCoordinateHom p N.subtype))
  map_mul' d e := Subtype.ext (map_mul (wreathCoordinateHom p N.subtype) d e)

theorem toWreathBaseSubgroup_surjective (N : Subgroup H) :
    Function.Surjective (toWreathBaseSubgroup p N) := by
  intro x
  obtain ⟨hr, hl⟩ := (mem_baseSubgroup_iff N x.val).mp x.property
  refine ⟨fun i => ⟨x.val.left i, hl i⟩, ?_⟩
  apply Subtype.ext
  ext i
  · rfl
  · exact hr.symm

theorem wreathBaseSubgroup_isPerfect (N : Subgroup H) [Group.IsPerfect N] :
    Group.IsPerfect (baseSubgroup (rho := p) N) := by
  letI : Group.IsPerfect (I → N) := componentProduct_isPerfect (fun _ : I => N)
  exact Group.IsPerfect.ofSurjective (f := toWreathBaseSubgroup p N)
    (toWreathBaseSubgroup_surjective p N)

/-- The embedded scalar kernel already centralizes the nontrivial base
subgroup before quotienting. -/
theorem wreath_central_scalar_kernel_le_centralizer
    (N : Subgroup H) (hN : N ≠ ⊥) (ω : Subgroup.center N →* ℂˣ) :
    wreathScalarKernel p (N.subtype.comp (Subgroup.center N).subtype) ω ≤
      Subgroup.centralizer (G := PermutationWreathProduct H p)
        (baseSubgroup (rho := p) N : Set (PermutationWreathProduct H p)) := by
  rintro z ⟨d, hd, rfl⟩
  apply (mem_centralizer_baseSubgroup_iff N hN _).mpr
  constructor
  · simp [wreathCoordinateHom]
  · intro i
    apply Subgroup.mem_centralizer_iff.mpr
    intro n hn
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp (d i).property ⟨n, hn⟩)

/-- The entire quotient centralizer is the image of the embedded product
of the original centralizer. Normality of this specific scalar kernel is
discharged by `wreath_centralCharacter_kernel_normal` in the source setting. -/
theorem centralizer_wreath_scalar_quotient
    (N : Subgroup H) [Group.IsPerfect N] (hN : N ≠ ⊥)
    (hp : Function.Injective p) (ω : Subgroup.center N →* ℂˣ)
    [(wreathScalarKernel p (N.subtype.comp (Subgroup.center N).subtype) ω).Normal] :
    let W := wreathScalarKernel p (N.subtype.comp (Subgroup.center N).subtype) ω
    Subgroup.centralizer (G := PermutationWreathProduct H p ⧸ W)
        ((baseSubgroup (rho := p) N).map (QuotientGroup.mk' W) :
          Set (PermutationWreathProduct H p ⧸ W)) =
      (baseSubgroup (rho := p) (Subgroup.centralizer (N : Set H))).map
        (QuotientGroup.mk' W) := by
  dsimp only
  letI := wreathBaseSubgroup_isPerfect p N
  rw [centralizer_quotient_eq_map_of_perfect _ _
    (wreath_central_scalar_kernel_le_centralizer p N hN ω),
    centralizer_baseSubgroup N hN hp]

end Feit
