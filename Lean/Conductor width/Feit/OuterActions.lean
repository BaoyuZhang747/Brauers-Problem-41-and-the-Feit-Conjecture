import Mathlib.GroupTheory.Nilpotent

/-!
# The actual outer quotient of an ambient conjugation action

This formalizes the group quotient displayed in round08 `red:primitive`:
the image of `V → Aut(N)`, modulo the automorphisms induced by `N`, is
isomorphic to `V / (N C_V(N))`. Nilpotence follows from the actual quotient
map out of `V / (N C)` when `C` centralizes `N`.
-/

namespace Feit

variable {V : Type*} [Group V]

/-- The conjugation action of the original ambient group on its normal
subgroup. -/
def conjugationAction (N : Subgroup V) [N.Normal] : V →* MulAut N :=
  MulAut.conjNormal

@[simp] theorem conjugationAction_apply_coe (N : Subgroup V) [N.Normal]
    (g : V) (n : N) : (conjugationAction N g n : V) = g * n * g⁻¹ := rfl

/-- The kernel of ambient conjugation is the actual centralizer. -/
theorem conjugationAction_ker (N : Subgroup V) [N.Normal] :
    (conjugationAction N).ker = Subgroup.centralizer N := by
  ext g
  constructor
  · intro hg n hn
    have heq := congrArg (fun a : MulAut N => (a ⟨n, hn⟩ : V)) hg
    change g * n * g⁻¹ = n at heq
    exact (mul_inv_eq_iff_eq_mul.mp heq).symm
  · intro hg
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    change g * n * g⁻¹ = n
    rw [← hg n n.property, mul_inv_cancel_right]

/-- Restricting the ambient action to `N` is precisely its usual inner
automorphism homomorphism. -/
theorem conjugationAction_comp_subtype (N : Subgroup V) [N.Normal] :
    (conjugationAction N).comp N.subtype = (MulAut.conj : N →* MulAut N) := by
  ext n m
  rfl

/-- The subgroup of `Aut(N)` actually induced by the ambient group. -/
abbrev conjugationImage (N : Subgroup V) [N.Normal] : Subgroup (MulAut N) :=
  (conjugationAction N).range

/-- Inner automorphisms, as a subgroup of the actual ambient action image. -/
def innerActionSubgroup (N : Subgroup V) [N.Normal] : Subgroup (conjugationImage N) :=
  N.map (conjugationAction N).rangeRestrict

instance innerActionSubgroup_normal (N : Subgroup V) [N.Normal] :
    (innerActionSubgroup N).Normal :=
  Subgroup.Normal.map inferInstance _ (conjugationAction N).rangeRestrict_surjective

/-- The subgroup just defined really consists of the inner automorphisms of
`N`, viewed in `Aut(N)` through the image inclusion. -/
theorem innerActionSubgroup_map_subtype (N : Subgroup V) [N.Normal] :
    (innerActionSubgroup N).map (conjugationImage N).subtype =
      (MulAut.conj : N →* MulAut N).range := by
  change (N.map (conjugationAction N).rangeRestrict).map
    (conjugationAction N).range.subtype = _
  rw [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict]
  simpa only [N.range_subtype, conjugationAction_comp_subtype] using
    MonoidHom.map_range (conjugationAction N) N.subtype

/-- The actual homomorphism to the action image modulo inner automorphisms. -/
def outerActionMap (N : Subgroup V) [N.Normal] :
    V →* (conjugationImage N) ⧸ innerActionSubgroup N :=
  (QuotientGroup.mk' (innerActionSubgroup N)).comp
    (conjugationAction N).rangeRestrict

theorem outerActionMap_surjective (N : Subgroup V) [N.Normal] :
    Function.Surjective (outerActionMap N) :=
  (QuotientGroup.mk'_surjective (innerActionSubgroup N)).comp
    (conjugationAction N).rangeRestrict_surjective

/-- Inner ambient actions are precisely the products of elements of `N`
and elements centralizing `N`. -/
theorem outerActionMap_ker (N : Subgroup V) [N.Normal] :
    (outerActionMap N).ker = N ⊔ Subgroup.centralizer N := by
  rw [outerActionMap, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  change (N.map (conjugationAction N).rangeRestrict).comap
    (conjugationAction N).rangeRestrict = _
  rw [Subgroup.comap_map_eq, MonoidHom.ker_rangeRestrict, conjugationAction_ker]

/-- The displayed outer-action quotient in the primitive reduction, as an
actual multiplicative equivalence of quotient groups. -/
noncomputable def outerActionQuotientEquiv (N : Subgroup V) [N.Normal] :
    (conjugationImage N) ⧸ innerActionSubgroup N ≃*
      V ⧸ (N ⊔ Subgroup.centralizer N) :=
  (QuotientGroup.quotientKerEquivOfSurjective (outerActionMap N)
    (outerActionMap_surjective N)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (outerActionMap_ker N))

/-- The action quotient is a homomorphic image of `V/(N C)` whenever `C`
centralizes `N`. The kernel inclusion is proved from the actual action. -/
def outerActionFromCentralQuotient
    (N C : Subgroup V) [N.Normal] [(N ⊔ C).Normal]
    (hC : C ≤ Subgroup.centralizer N) :
    V ⧸ (N ⊔ C) →* (conjugationImage N) ⧸ innerActionSubgroup N :=
  QuotientGroup.lift (N ⊔ C) (outerActionMap N) (by
    rw [outerActionMap_ker]
    exact sup_le le_sup_left (hC.trans le_sup_right))

theorem outerActionFromCentralQuotient_surjective
    (N C : Subgroup V) [N.Normal] [(N ⊔ C).Normal]
    (hC : C ≤ Subgroup.centralizer N) :
    Function.Surjective (outerActionFromCentralQuotient N C hC) :=
  QuotientGroup.lift_surjective_of_surjective (N ⊔ C) (outerActionMap N)
    (outerActionMap_surjective N) _

/-- Nilpotence of the manuscript's ambient quotient passes to the actual
outer-action quotient. -/
theorem outerActionQuotient_isNilpotent
    (N C : Subgroup V) [N.Normal] [(N ⊔ C).Normal]
    (hC : C ≤ Subgroup.centralizer N) [Group.IsNilpotent (V ⧸ (N ⊔ C))] :
    Group.IsNilpotent ((conjugationImage N) ⧸ innerActionSubgroup N) :=
  Group.nilpotent_of_surjective (outerActionFromCentralQuotient N C hC)
    (outerActionFromCentralQuotient_surjective N C hC)

end Feit
