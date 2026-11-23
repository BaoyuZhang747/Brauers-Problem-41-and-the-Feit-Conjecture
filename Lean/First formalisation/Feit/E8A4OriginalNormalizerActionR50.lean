import Feit.TypeA4PairFaithfulQuotientActionR20
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The original root action, its literal lattice-quotient descent, and the
eight signed factor decomposition determine the normalizer kernel and range.
The same algebraic normalizer/root-subgroup and maximal-torus dictionary is a
separate source attachment. No cyclic quotient or four-coset premise is used. -/
noncomputable section
namespace Feit.E8A4OriginalNormalizerActionR50
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open TypeA4PairSignedStabilizerR20 TypeA4PairQuotientQuarterTurnR20
open TypeA4PairFaithfulQuotientActionR20

variable {H : Type*} [Group H] (K : Subgroup H)

/-- Raw same-object root and lattice data. `K` is the Weyl preimage of the
original connected subgroup, not a proposed discriminant kernel. -/
structure Source where
  rootAction : H →* Equiv.Perm WeightPair
  quotientAction : H →* Equiv.Perm GlueQuotient
  rootKernel : rootAction.ker ≤ K
  preserves : ∀ h, PreservesGlue (rootAction h)
  descent : ∀ (h : H) (x : glued),
    quotientAction h (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      QuotientAddGroup.mk' (rootPair.comap glued.subtype)
        ⟨rootAction h x.val, (preserves h x.val).mp x.property⟩
  weylDifference : ∀ k ∈ K, ∀ x : WeightPair, rootAction k x - x ∈ rootPair
  factorization : ∀ h : H, ∃ k ∈ K, ∃ f : Equiv.Perm WeightPair,
    SignedFactorPermutation f ∧ rootAction h = rootAction k * f

namespace Source
variable {K} (S : Source K)

theorem original_weyl_trivial {k : H} (hk : k ∈ K) :
    S.quotientAction k = 1 := by
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (rootPair.comap glued.subtype) y
  rw [S.descent]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change S.rootAction k x.val - x.val ∈ rootPair
  exact S.weylDifference k hk x.val

/-- Reduce an original root action by an actual Weyl element. The retained
signed stabilizer theorem supplies the four possibilities and their action. -/
theorem original_reduction (h : H) :
    ∃ f : glueSymmetries,
      S.quotientAction h = TypeA4PairFaithfulQuotientActionR20.quotientAction f ∧
      ∃ k ∈ K, S.rootAction h = S.rootAction k * f.val := by
  obtain ⟨k, hk, f, hf, heq⟩ := S.factorization h
  have hp : PreservesGlue f := by
    intro x
    calc
      x ∈ glued ↔ S.rootAction h x ∈ glued := S.preserves h x
      _ ↔ S.rootAction k (f x) ∈ glued := by rw [heq]; rfl
      _ ↔ f x ∈ glued := (S.preserves k (f x)).symm
  let f0 : glueSymmetries := ⟨f, (mem_glueSymmetries_iff f).mpr ⟨hf, hp⟩⟩
  have hd : S.quotientAction h = S.quotientAction k *
      TypeA4PairFaithfulQuotientActionR20.quotientAction f0 := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (rootPair.comap glued.subtype) y
    rw [S.descent, Equiv.Perm.mul_apply, quotientAction_mk, S.descent]
    congr 1
    apply Subtype.ext
    exact congrArg (fun e : Equiv.Perm WeightPair => e x.val) heq
  refine ⟨f0, ?_, k, hk, heq⟩
  simpa only [S.original_weyl_trivial hk, one_mul] using hd

theorem original_kernel : S.quotientAction.ker = K := by
  apply Subgroup.ext
  intro h
  constructor
  · intro hh
    obtain ⟨f, hf, k, hk, heq⟩ := S.original_reduction h
    have hf1 : f = 1 := quotientAction_injective (by
      rw [← hf, map_one]
      exact hh)
    have ha : S.rootAction h = S.rootAction k := by simpa only [hf1, OneMemClass.coe_one, mul_one] using heq
    have hkh : k⁻¹ * h ∈ K := S.rootKernel (by
      change S.rootAction (k⁻¹ * h) = 1
      rw [map_mul, map_inv, ha, inv_mul_cancel])
    simpa only [mul_inv_cancel_left] using K.mul_mem hk hkh
  · intro hh
    exact S.original_weyl_trivial hh

/-- Every original representative with the specified root action induces the
same literal quarter-turn on the actual weight/root quotient. -/
theorem original_turn_value (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) :
    S.quotientAction w = quotientQuarterTurn.toEquiv := by
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (rootPair.comap glued.subtype) y
  rw [S.descent]
  calc
    _ = QuotientAddGroup.mk' (rootPair.comap glued.subtype) (gluedQuarterTurn x) := by
      congr 1
      apply Subtype.ext
      exact congrArg (fun e : Equiv.Perm WeightPair => e x.val) hw
    _ = _ := (quotientQuarterTurn_mk x).symm

theorem original_range (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) :
    S.quotientAction.range = TypeA4PairFaithfulQuotientActionR20.quotientAction.range := by
  apply le_antisymm
  · rintro y ⟨h, rfl⟩
    obtain ⟨f, hf, _⟩ := S.original_reduction h
    exact ⟨f, hf.symm⟩
  · rintro y ⟨f, rfl⟩
    refine ⟨w ^ (exponent f).val, ?_⟩
    rw [map_pow, S.original_turn_value w hw]
    rfl

variable [K.Normal]

/-- The original quotient is identified by the derived kernel and range. -/
def originalQuotientEquiv (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) : H ⧸ K ≃* glueSymmetries :=
  (QuotientGroup.quotientMulEquivOfEq S.original_kernel.symm).trans
    ((QuotientGroup.quotientKerEquivRange S.quotientAction).trans
      ((MulEquiv.subgroupCongr (S.original_range w hw)).trans
        (MonoidHom.ofInjective quotientAction_injective).symm))

theorem original_quotient_action (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) (h : H) :
    TypeA4PairFaithfulQuotientActionR20.quotientAction
      (S.originalQuotientEquiv w hw (QuotientGroup.mk' K h)) = S.quotientAction h := by
  exact MonoidHom.apply_ofInjective_symm quotientAction_injective _

theorem original_quotient_card (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) : Nat.card (H ⧸ K) = 4 := by
  exact (Nat.card_congr (S.originalQuotientEquiv w hw).toEquiv).trans glueSymmetries_card

theorem original_quotient_cyclic (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) : IsCyclic (H ⧸ K) :=
  (S.originalQuotientEquiv w hw).isCyclic.mpr glueSymmetries_cyclic

theorem original_every_lift_order (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) : orderOf (QuotientGroup.mk' K w) = 4 := by
  have he := (S.originalQuotientEquiv w hw).orderOf_eq (QuotientGroup.mk' K w)
  have hq := orderOf_injective TypeA4PairFaithfulQuotientActionR20.quotientAction
    quotientAction_injective (S.originalQuotientEquiv w hw (QuotientGroup.mk' K w))
  rw [S.original_quotient_action, S.original_turn_value w hw,
    quotientQuarterTurn_order] at hq
  exact he.symm.trans hq.symm

theorem original_every_lift_generates (w : H)
    (hw : S.rootAction w = quarterTurn.toEquiv) :
    ∀ y : H ⧸ K, ∃ n : ℕ, y = (QuotientGroup.mk' K w) ^ n := by
  intro y
  let f := S.originalQuotientEquiv w hw y
  refine ⟨(exponent f).val, ?_⟩
  apply (S.originalQuotientEquiv w hw).injective
  apply quotientAction_injective
  rw [map_pow, map_pow, S.original_quotient_action, S.original_turn_value w hw]
  rfl

end Source

set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check Source.original_weyl_trivial
set_option pp.maxSteps 20000 in
#check Source.original_reduction
set_option pp.maxSteps 20000 in
#check Source.original_kernel
set_option pp.maxSteps 20000 in
#check Source.original_turn_value
set_option pp.maxSteps 20000 in
#check Source.original_range
set_option pp.maxSteps 20000 in
#check Source.originalQuotientEquiv
set_option pp.maxSteps 20000 in
#check Source.original_quotient_action
set_option pp.maxSteps 20000 in
#check Source.original_quotient_card
set_option pp.maxSteps 20000 in
#check Source.original_quotient_cyclic
set_option pp.maxSteps 20000 in
#check Source.original_every_lift_order
set_option pp.maxSteps 20000 in
#check Source.original_every_lift_generates
end Feit.E8A4OriginalNormalizerActionR50
