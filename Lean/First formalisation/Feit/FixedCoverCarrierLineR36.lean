import Feit.CyclicCarrierValueField
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.SemidirectProduct

/-! The literal product and line step of exc:fixed-cover-carrier.
The disjointness and pointwise fixedness below are native outputs of the
original fixed-cover construction, not published-input predicates. The
complement is an actual group A, even when its action on N is not faithful.
Only the two finite carrier factors are required finite; N need not be finite.
-/
noncomputable section
namespace Feit.FixedCoverCarrierLineR36

variable {N A : Type*} [Group N] [Group A]

/-- Multiplication identifies commuting disjoint subgroups with their literal join. -/
def productEquiv (Z X : Subgroup N)
    (hc : ∀ z : Z, ∀ x : X, Commute (z : N) (x : N))
    (hd : Disjoint Z X) : Z × X ≃* ↥(Z ⊔ X) := by
  let m : Z × X →* N :=
    { toFun := fun v => (v.1 : N) * (v.2 : N)
      map_one' := one_mul 1
      map_mul' := fun v w => (hc w.1 v.2).mul_mul_mul_comm (v.1 : N) (w.2 : N) }
  have hi : Function.Injective m := Subgroup.mul_injective_of_disjoint hd
  have hr : m.range = Z ⊔ X := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact Subgroup.mul_mem_sup v.1.property v.2.property
    · apply sup_le
      · intro z hz
        exact ⟨(⟨z, hz⟩, 1), mul_one z⟩
      · intro x hx
        exact ⟨(1, ⟨x, hx⟩), one_mul x⟩
  exact (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hr)

theorem productEquiv_apply (Z X : Subgroup N)
    (hc : ∀ z : Z, ∀ x : X, Commute (z : N) (x : N))
    (hd : Disjoint Z X) (v : Z × X) :
    (productEquiv Z X hc hd v : N) = (v.1 : N) * (v.2 : N) := rfl

/-- The primitive line on the actual Z join <x>, including order one. -/
theorem lower_line (Z : Subgroup N) (x : N)
    (hc : Z ≤ Subgroup.center N) (hd : Disjoint Z (Subgroup.zpowers x))
    (epsilon : Z →* ℂˣ)
    (hsign : ∀ z, (epsilon z : ℂ) = 1 ∨ (epsilon z : ℂ) = -1)
    {n : ℕ} (hn : 0 < n) (horder : orderOf x = n)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) n) :
    ∃ theta : ↥(Z ⊔ Subgroup.zpowers x) →* ℂˣ,
      (∀ z : Z, theta ⟨z, (show Z ≤ Z ⊔ Subgroup.zpowers x from le_sup_left) z.property⟩ = epsilon z) ∧
      theta ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩ = zeta ∧
      characterField (fun l => (theta l : ℂ)) = cyclotomicField n := by
  let X := Subgroup.zpowers x
  let g : X := ⟨x, Subgroup.mem_zpowers x⟩
  have hg : ∀ y : X, y ∈ Subgroup.zpowers g := by
    intro y
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp y.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  have ho : orderOf g = n := (Subgroup.orderOf_mk _ _).trans horder
  let chi := CyclicCarrierValueField.cyclicLine g hg zeta hzeta ho
  have hcomm : ∀ z : Z, ∀ y : X, Commute (z : N) (y : N) := by
    intro z y
    exact (Subgroup.mem_center_iff.mp (hc z.property) (y : N)).symm
  let e := productEquiv Z X hcomm hd
  let theta : ↥(Z ⊔ X) →* ℂˣ := (epsilon.coprod chi).comp e.symm.toMonoidHom
  have he (v : Z × X) : theta (e v) = epsilon v.1 * chi v.2 := by
    simp only [theta, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, MonoidHom.coprod_apply]
  refine ⟨theta, ?_, ?_, ?_⟩
  · intro z
    have hz : (⟨z, (show Z ≤ Z ⊔ X from le_sup_left) z.property⟩ : ↥(Z ⊔ X)) = e (z, 1) := by
      apply Subtype.ext
      simp only [e, productEquiv_apply, OneMemClass.coe_one, mul_one]
    rw [hz, he, map_one, mul_one]
  · have hx : (⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩ : ↥(Z ⊔ X)) = e (1, g) := by
      apply Subtype.ext
      simp only [e, productEquiv_apply, OneMemClass.coe_one, one_mul, g]
    rw [hx, he, map_one, one_mul]
    exact CyclicCarrierValueField.cyclicLine_generator g hg zeta hzeta ho
  · have ht := characterField_comp_eq_of_surjective
      (fun v : Z × X => (epsilon.coprod chi v : ℂ)) e.symm e.symm.surjective
    refine ht.trans ?_
    rw [CyclicCarrierValueField.coprod_field,
      CyclicCarrierValueField.cyclicLine_field g hg hn zeta hzeta ho]
    apply sup_eq_right.mpr
    apply characterField_le_iff.mpr
    intro z
    rcases hsign z with hz | hz
    · rw [hz]; exact one_mem _
    · rw [hz]; exact neg_mem (one_mem _)

/-- Actual complementary coordinates, without identifying A with its action image. -/
def upperEmbedding (phi : A →* MulAut N) (L : Subgroup N)
    (hfix : ∀ a : A, ∀ l : L, phi a (l : N) = l) :
    L × A →* (N ⋊[phi] A) where
  toFun v := ⟨v.1, v.2⟩
  map_one' := rfl
  map_mul' v w := SemidirectProduct.ext (by
    change (v.1 : N) * (w.1 : N) = (v.1 : N) * phi v.2 (w.1 : N)
    rw [hfix]) rfl

/-- Its range is literally the join of the lower subgroup and actual complement. -/
theorem upper_range (phi : A →* MulAut N) (L : Subgroup N)
    (hfix : ∀ a : A, ∀ l : L, phi a (l : N) = l) :
    (upperEmbedding phi L hfix).range =
      L.map (SemidirectProduct.inl : N →* N ⋊[phi] A) ⊔
        (SemidirectProduct.inr : A →* N ⋊[phi] A).range := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [show upperEmbedding phi L hfix v =
      SemidirectProduct.inl (v.1 : N) * SemidirectProduct.inr v.2 from
        SemidirectProduct.mk_eq_inl_mul_inr _ _]
    exact Subgroup.mul_mem_sup ⟨v.1, v.1.property, rfl⟩ ⟨v.2, rfl⟩
  · apply sup_le
    · rintro _ ⟨l, hl, rfl⟩
      exact ⟨(⟨l, hl⟩, 1), rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨(1, a), rfl⟩

/-- The same lower line extended trivially across the actual complementary factor. -/
theorem upper_line (phi : A →* MulAut N) (L : Subgroup N)
    (hfix : ∀ a : A, ∀ l : L, phi a (l : N) = l)
    (theta : L →* ℂˣ) :
    ∃ e : L × A ≃* (upperEmbedding phi L hfix).range,
      (∀ v, (e v : N ⋊[phi] A) = ⟨v.1, v.2⟩) ∧
      ∃ Y : (upperEmbedding phi L hfix).range →* ℂˣ,
        (∀ l a, Y (e (l, a)) = theta l) ∧
        characterField (fun h => (Y h : ℂ)) = characterField (fun l => (theta l : ℂ)) := by
  have hi : Function.Injective (upperEmbedding phi L hfix) := by
    intro v w hv
    exact Prod.ext (Subtype.ext (congrArg SemidirectProduct.left hv))
      (congrArg SemidirectProduct.right hv)
  let e := MonoidHom.ofInjective hi
  let Y : (upperEmbedding phi L hfix).range →* ℂˣ :=
    (theta.comp (MonoidHom.fst L A)).comp e.symm.toMonoidHom
  refine ⟨e, fun _ => rfl, Y, ?_, ?_⟩
  · intro l a
    simp only [Y, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  · exact (characterField_comp_eq_of_surjective
      (fun v : L × A => (theta v.1 : ℂ)) e.symm e.symm.surjective).trans
        (characterField_comp_eq_of_surjective (fun l => (theta l : ℂ))
          Prod.fst (fun l => ⟨(l, 1), rfl⟩))

end Feit.FixedCoverCarrierLineR36
