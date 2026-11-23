import Feit.E6ZeroSameLiftPeriodsR55

/-! Original outer-coordinate attachment on the SAME semidirect ambient.
The supplied equivalence is the actual pinned field/graph coordinate map.
Only right coordinates are projected: a lift (g,q) keeps its nontrivial
power c or c*gamma upstairs. No upper character is transported or selected.
The split graph-enlarged subgroup below is not the odd middleL. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOuterCoordinatePeriodsR55
open CyclicNormCarrier

private instance finiteSemidirect {N Q : Type*} [Group N] [Finite N]
    [Group Q] [Finite Q] (action : Q →* MulAut N) : Finite (N ⋊[action] Q) :=
  Finite.of_equiv (N × Q) SemidirectProduct.equivProd.symm

variable {N Q : Type*} [Group N] [Finite N] [Group Q] [Finite Q]
  (action : Q →* MulAut N)

abbrev base : Subgroup (N ⋊[action] Q) :=
  (SemidirectProduct.rightHom : (N ⋊[action] Q) →* Q).ker

/-- Exact quotient coordinates remove only the original normal factor. -/
def outerQuotient : (N ⋊[action] Q) ⧸ base action ≃* Q :=
  QuotientGroup.quotientKerEquivOfRightInverse
    (SemidirectProduct.rightHom : (N ⋊[action] Q) →* Q)
    SemidirectProduct.inr (fun _ => rfl)

theorem outerQuotient_value (g : N) (q : Q) :
    outerQuotient action (QuotientGroup.mk' (base action) (⟨g,q⟩ : N ⋊[action] Q)) = q := rfl

/-- A prescribed cyclic coordinate computes period of the SAME lift. -/
theorem cyclic_period (n : ℕ) (e : Q ≃* Multiplicative (ZMod n))
    (q : Q) (hq : e q = Multiplicative.ofAdd 1) (g : N) :
    period (base action) (⟨g,q⟩ : N ⋊[action] Q) = n := by
  rw [E6OriginalTwistedLineR38.period_of_projection
    (SemidirectProduct.rightHom : (N ⋊[action] Q) →* Q) (base action) rfl]
  change orderOf q = n
  rw [← e.orderOf_eq q, hq]
  exact ZMod.addOrderOf_one n

/-- The actual cyclic coordinate proves quotient generation, without h^n=1. -/
theorem cyclic_generates (n : ℕ) [NeZero n]
    (e : Q ≃* Multiplicative (ZMod n))
    (q : Q) (hq : e q = Multiplicative.ofAdd 1) (g : N) :
    Subgroup.zpowers (QuotientGroup.mk' (base action) (⟨g,q⟩ : N ⋊[action] Q)) = ⊤ := by
  let t := (outerQuotient action).trans e
  apply top_unique
  intro x _
  refine ⟨((t x).toAdd.val : ℤ), ?_⟩
  apply t.injective
  rw [map_zpow]
  change (e q) ^ ((t x).toAdd.val : ℤ) = t x
  rw [hq, zpow_natCast, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
  rfl

section Split
variable (f : ℕ) [NeZero f]
  (e : Q ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))

def fieldProjection : (N ⋊[action] Q) →* Multiplicative (ZMod f) :=
  (MonoidHom.fst _ _).comp
    (e.toMonoidHom.comp (SemidirectProduct.rightHom : (N ⋊[action] Q) →* Q))

abbrev graphCover : Subgroup (N ⋊[action] Q) := (fieldProjection action f e).ker

/-- The literal field-coordinate kernel equals base plus the actual graph. -/
theorem split_graph_cover (gamma : Q)
    (hgamma : e gamma = (1, Multiplicative.ofAdd 1)) :
    base action ⊔ Subgroup.zpowers (SemidirectProduct.inr gamma : N ⋊[action] Q) =
      graphCover action f e := by
  apply le_antisymm
  · apply sup_le
    · intro x hx
      change (e x.right).1 = 1
      change x.right = 1 at hx
      rw [hx, map_one]
      rfl
    · apply Subgroup.zpowers_le.mpr
      change (e gamma).1 = 1
      rw [hgamma]
  · intro x hx
    change (e x.right).1 = 1 at hx
    let k := (e x.right).2.toAdd.val
    have hk : (Multiplicative.ofAdd (1 : ZMod 2)) ^ k = (e x.right).2 := by
      rw [← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
      rfl
    have hright : gamma ^ k = x.right := by
      apply e.injective
      rw [map_pow, hgamma]
      apply Prod.ext
      · change (1 : Multiplicative (ZMod f)) ^ k = (e x.right).1
        rw [one_pow, hx]
      · exact hk
    have hg : (SemidirectProduct.inr x.right : N ⋊[action] Q) ∈
        base action ⊔ Subgroup.zpowers (SemidirectProduct.inr gamma : N ⋊[action] Q) := by
      rw [← hright, map_pow]
      exact Subgroup.mem_sup_right
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    have hb : (SemidirectProduct.inl x.left : N ⋊[action] Q) ∈ base action := rfl
    simpa only [SemidirectProduct.inl_left_mul_inr_right] using
      (Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) hg)

/-- The same graph has order two; the lift's field period is computed in D0. -/
theorem split_periods (gamma q : Q)
    (hgamma : e gamma = (1, Multiplicative.ofAdd 1))
    (hq : (e q).1 = Multiplicative.ofAdd 1) (g : N) :
    period (base action) (SemidirectProduct.inr gamma : N ⋊[action] Q) = 2 ∧
    (SemidirectProduct.inr gamma : N ⋊[action] Q) ^ 2 = 1 ∧
    period (graphCover action f e) (⟨g,q⟩ : N ⋊[action] Q) = f := by
  have ho : orderOf gamma = 2 := by
    rw [← e.orderOf_eq gamma, hgamma]
    change orderOf ((MonoidHom.inr (Multiplicative (ZMod f))
      (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1)) = 2
    rw [orderOf_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact ZMod.addOrderOf_one 2
  refine ⟨?_, ?_, ?_⟩
  · rw [E6OriginalTwistedLineR38.period_of_projection
      (SemidirectProduct.rightHom : (N ⋊[action] Q) →* Q) (base action) rfl]
    exact ho
  · rw [← map_pow]
    have hh : gamma ^ 2 = 1 := by simpa only [ho] using pow_orderOf_eq_one gamma
    rw [hh, map_one]
  · rw [E6OriginalTwistedLineR38.period_of_projection
      (fieldProjection action f e) (graphCover action f e) rfl]
    change orderOf ((e q).1) = f
    rw [hq]
    exact ZMod.addOrderOf_one f

/-- The SAME non-pure lift generates the graph-enlarged quotient. -/
theorem split_generates (q : Q) (hq : (e q).1 = Multiplicative.ofAdd 1) (g : N) :
    Subgroup.zpowers (QuotientGroup.mk' (graphCover action f e)
      (⟨g,q⟩ : N ⋊[action] Q)) = ⊤ := by
  let t := QuotientGroup.quotientKerEquivOfRightInverse (fieldProjection action f e)
    (fun y => (SemidirectProduct.inr (e.symm (y,1)) : N ⋊[action] Q))
    (fun y => congrArg Prod.fst (e.apply_symm_apply (y,1)))
  apply top_unique
  intro x _
  refine ⟨((t x).toAdd.val : ℤ), ?_⟩
  apply t.injective
  rw [map_zpow]
  change (e q).1 ^ ((t x).toAdd.val : ℤ) = t x
  rw [hq, zpow_natCast, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
  rfl

end Split
end Feit.E6ZeroOuterCoordinatePeriodsR55
