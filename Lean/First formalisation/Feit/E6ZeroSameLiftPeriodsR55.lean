import Feit.E6ZeroSameBDiagonalR55
import Feit.E6SplitOriginalPeriodsR45

/-! Quotient periods for the SAME Lang lift (g,phi).
Only right-coordinate facts are transferred from the pure actor. In particular
no assertion that the actual lift has f-th power one is made. Its nontrivial
cyclic coordinate c, and c*gamma in the twisted case, stay unchanged upstream.
The twisted actor is the actual cyclic group of order 2*f, with no extra C2. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSameLiftPeriodsR55
open CyclicNormCarrier E6SplitGraphFieldRangeR43 AbelianTwoSemidirectGeometry

/-- Modding out the actual normal factor removes only the left coordinate. -/
theorem same_right_quotient {N Q : Type*} [Group N] [Group Q]
    (action : Q →* MulAut N) (D : Subgroup (N ⋊[action] Q)) [D.Normal]
    (hD : (SemidirectProduct.inl : N →* N ⋊[action] Q).range ≤ D)
    (g : N) (phi : Q) :
    QuotientGroup.mk' D (⟨g,phi⟩ : N ⋊[action] Q) =
      QuotientGroup.mk' D (SemidirectProduct.inr phi) := by
  have hi : QuotientGroup.mk' D (SemidirectProduct.inl g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hD ⟨g,rfl⟩)
  rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, hi, one_mul]

section Split
variable {N : Type} [Group N] [Finite N] (f : ℕ) [NeZero f]
  (action : Actors f →* MulAut N)

/-- The same non-pure lift has the field period modulo the middle subgroup. -/
theorem split_field_period (g : N) :
    period (E6SplitOriginalPeriodsR45.middle f action)
      (⟨g,(1,Multiplicative.ofAdd 1)⟩ : N ⋊[action] Actors f) = f := by
  have hm : (SemidirectProduct.inl : N →* N ⋊[action] Actors f).range ≤
      E6SplitOriginalPeriodsR45.middle f action := by
    rw [← normalN_eq_range action]
    exact normalN_le_middleL action
  change orderOf (QuotientGroup.mk' (E6SplitOriginalPeriodsR45.middle f action)
    (⟨g,(1,Multiplicative.ofAdd 1)⟩ : N ⋊[action] Actors f)) = f
  rw [same_right_quotient action _ hm]
  exact E6SplitOriginalPeriodsR45.field_period f action

/-- The same lift generates the same middle quotient, not a new complement. -/
theorem split_field_generates (g : N) :
    Subgroup.zpowers (QuotientGroup.mk' (E6SplitOriginalPeriodsR45.middle f action)
      (⟨g,(1,Multiplicative.ofAdd 1)⟩ : N ⋊[action] Actors f)) = ⊤ := by
  have hm : (SemidirectProduct.inl : N →* N ⋊[action] Actors f).range ≤
      E6SplitOriginalPeriodsR45.middle f action := by
    rw [← normalN_eq_range action]
    exact normalN_le_middleL action
  rw [same_right_quotient action _ hm]
  exact E6SplitOriginalPeriodsR45.field_generates f action

/-- Exact separate D and D0 quotient data for the original split caller. -/
theorem split_quotient_data (g : N) :
    E6SplitOriginalPeriodsR45.base f action ⊔
      Subgroup.zpowers (E6SplitOriginalPeriodsR45.graph f action) =
        E6SplitOriginalPeriodsR45.middle f action ∧
    period (E6SplitOriginalPeriodsR45.base f action)
      (E6SplitOriginalPeriodsR45.graph f action) = 2 ∧
    E6SplitOriginalPeriodsR45.graph f action ^ 2 = 1 ∧
    period (E6SplitOriginalPeriodsR45.middle f action)
      (⟨g,(1,Multiplicative.ofAdd 1)⟩ : N ⋊[action] Actors f) = f ∧
    Subgroup.zpowers (QuotientGroup.mk' (E6SplitOriginalPeriodsR45.middle f action)
      (⟨g,(1,Multiplicative.ofAdd 1)⟩ : N ⋊[action] Actors f)) = ⊤ ∧
    QuotientGroup.mk' (E6SplitOriginalPeriodsR45.base f action)
      (⟨g,(1,Multiplicative.ofAdd 1)⟩ : N ⋊[action] Actors f) =
      QuotientGroup.mk' (E6SplitOriginalPeriodsR45.base f action)
        (E6SplitOriginalPeriodsR45.field f action) := by
  exact ⟨E6SplitOriginalPeriodsR45.middle_eq_graph_cover f action,
    E6SplitOriginalPeriodsR45.graph_period f action,
    E6SplitOriginalPeriodsR45.graph_square f action,
    split_field_period f action g, split_field_generates f action g,
    same_right_quotient action _ le_rfl g (1,Multiplicative.ofAdd 1)⟩
end Split

section Twisted
variable {N : Type*} [Group N] [Finite N] (f : ℕ) [NeZero f]
  (action : Multiplicative (ZMod (2*f)) →* MulAut N)

/-- Right projection computes period 2*f for the SAME twisted Lang lift. -/
theorem twisted_field_period (g : N) :
    period (SemidirectProduct.rightHom :
      (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f))).ker
      (⟨g,Multiplicative.ofAdd 1⟩ : N ⋊[action] Multiplicative (ZMod (2*f))) = 2*f := by
  letI : Finite (N ⋊[action] Multiplicative (ZMod (2*f))) :=
    Finite.of_equiv (N × Multiplicative (ZMod (2*f))) SemidirectProduct.equivProd.symm
  rw [E6OriginalTwistedLineR38.period_of_projection SemidirectProduct.rightHom _ rfl]
  exact ZMod.addOrderOf_one (2*f)

/-- Literal cyclic coordinates give generation by that same twisted lift. -/
theorem twisted_field_generates (g : N) :
    Subgroup.zpowers (QuotientGroup.mk'
      (SemidirectProduct.rightHom :
        (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f))).ker
      (⟨g,Multiplicative.ofAdd 1⟩ : N ⋊[action] Multiplicative (ZMod (2*f)))) = ⊤ := by
  let e := QuotientGroup.quotientKerEquivOfRightInverse
    (SemidirectProduct.rightHom :
      (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f)))
    SemidirectProduct.inr (fun _ => rfl)
  apply top_unique
  intro x _
  refine ⟨((e x).toAdd.val : ℤ), ?_⟩
  apply e.injective
  rw [map_zpow]
  change (Multiplicative.ofAdd (1 : ZMod (2*f))) ^ ((e x).toAdd.val : ℤ) = e x
  rw [zpow_natCast, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
  rfl

/-- The actual order-2*f actor supplies only quotient data, retaining h^f=c*gamma. -/
theorem twisted_quotient_data (g : N) :
    period (SemidirectProduct.rightHom :
      (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f))).ker
      (⟨g,Multiplicative.ofAdd 1⟩ : N ⋊[action] Multiplicative (ZMod (2*f))) = 2*f ∧
    Subgroup.zpowers (QuotientGroup.mk'
      (SemidirectProduct.rightHom :
        (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f))).ker
      (⟨g,Multiplicative.ofAdd 1⟩ : N ⋊[action] Multiplicative (ZMod (2*f)))) = ⊤ ∧
    QuotientGroup.mk'
      (SemidirectProduct.rightHom :
        (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f))).ker
      (⟨g,Multiplicative.ofAdd 1⟩ : N ⋊[action] Multiplicative (ZMod (2*f))) =
      QuotientGroup.mk'
        (SemidirectProduct.rightHom :
          (N ⋊[action] Multiplicative (ZMod (2*f))) →* Multiplicative (ZMod (2*f))).ker
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)) := by
  refine ⟨twisted_field_period f action g, twisted_field_generates f action g, ?_⟩
  exact same_right_quotient action _
    SemidirectProduct.range_inl_eq_ker_rightHom.le g (Multiplicative.ofAdd 1)
end Twisted
end Feit.E6ZeroSameLiftPeriodsR55
