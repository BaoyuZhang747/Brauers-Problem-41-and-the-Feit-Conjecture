import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# A common lift from normalized quotient representatives

Source: pinned round-08 final-release-e `parts/reduction.tex`, lines 94–109,
especially `red:common-lift`.

The data below give actual group actions on a common normal group and the
factorisation V = N U. We choose representatives in U of the genuine quotient
V/N, normalize the identity representatives, and construct x(n s_q) = i(n)t_q.
Neither equivariance identity is an input. They follow from the construction
and the conjugation compatibility of the actions.

This is the group-theoretic construction. The scalar character on the action
kernel and the associated projective/Clifford representations are separate.
-/

namespace Feit.CommonLift

noncomputable section

variable {V Ω : Type*} [Group V] [Group Ω]

section Transversal

variable (N U : Subgroup V) [N.Normal]
variable (cover : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V))

include cover

/-- Every genuine quotient coset has a representative in the supplement. -/
theorem exists_representative (q : V ⧸ N) :
    ∃ u : U, QuotientGroup.mk' N (u : V) = q := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨n, u, hv⟩ := cover v
  refine ⟨u, ?_⟩
  have hn : QuotientGroup.mk' N (n : V) = 1 :=
    (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  rw [hv, map_mul, hn, one_mul]

/-- A chosen transversal in U, with the identity coset represented by 1. -/
def representative (q : V ⧸ N) : U := by
  classical
  exact if q = 1 then 1 else Classical.choose (exists_representative N U cover q)

@[simp] theorem representative_one : representative N U cover 1 = 1 := by
  classical
  simp [representative]

@[simp] theorem representative_quotient (q : V ⧸ N) :
    QuotientGroup.mk' N (representative N U cover q : V) = q := by
  classical
  by_cases h : q = 1
  · simp [h]
  · simpa only [representative, if_neg h] using
      Classical.choose_spec (exists_representative N U cover q)

/-- The normal-group coordinate in the transversal factorisation. -/
def normalPart (v : V) : N :=
  ⟨v * (representative N U cover (QuotientGroup.mk' N v) : V)⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N
      (v * (representative N U cover (QuotientGroup.mk' N v) : V)⁻¹) = 1
    rw [map_mul, map_inv, representative_quotient, mul_inv_cancel]⟩

theorem normalPart_factor (v : V) :
    (normalPart N U cover v : V) *
      (representative N U cover (QuotientGroup.mk' N v) : V) = v := by
  simp [normalPart, mul_assoc]

@[simp] theorem normalPart_one : normalPart N U cover 1 = 1 := by
  apply Subtype.ext
  simp [normalPart]

@[simp] theorem normalPart_representative (q : V ⧸ N) :
    normalPart N U cover (representative N U cover q : V) = 1 := by
  apply Subtype.ext
  change (representative N U cover q : V) *
    (representative N U cover
      (QuotientGroup.mk' N (representative N U cover q : V)) : V)⁻¹ = 1
  rw [representative_quotient, mul_inv_cancel]

theorem normalPart_mul_left (n : N) (v : V) :
    normalPart N U cover ((n : V) * v) = n * normalPart N U cover v := by
  apply Subtype.ext
  have hn : QuotientGroup.mk' N (n : V) = 1 :=
    (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  simp [normalPart, map_mul, hn, mul_assoc]

end Transversal

/-- Concrete input to the common-lift construction. The two actions really are
conjugation on the indicated embeddings of N. The supplement and matching
action lifts are the preceding pullback facts in the manuscript. -/
structure Data (N U : Subgroup V) [N.Normal] (H : Subgroup Ω) where
  embed : N →* Ω
  embed_injective : Function.Injective embed
  actionV : V →* MulAut N
  actionOmega : Ω →* MulAut N
  conjugationV : ∀ (v : V) (n : N),
    (actionV v n : V) = v * (n : V) * v⁻¹
  conjugationOmega : ∀ (ω : Ω) (n : N),
    embed (actionOmega ω n) = ω * embed n * ω⁻¹
  action_embed : ∀ n : N, actionOmega (embed n) = actionV (n : V)
  cover : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V)
  lower_compat : ∀ n : N, (n : V) ∈ U ↔ embed n ∈ H
  action_lift : ∀ u : U, ∃ h : H, actionOmega (h : Ω) = actionV (u : V)

namespace Data

variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}
variable (D : Data N U H)

/-- Construct the input data from the preceding pullback geometry itself.
The lower subgroup is the actual inverse image of the action image of H.
Its factorisation and intersection compatibility are derived here. -/
def ofPullback (i : N →* Ω) (hi : Function.Injective i)
    (c : V →* MulAut N) (π : Ω →* MulAut N)
    (hc : ∀ (v : V) (n : N), (c v n : V) = v * (n : V) * v⁻¹)
    (hπ : ∀ (ω : Ω) (n : N), i (π ω n) = ω * i n * ω⁻¹)
    (compatible : ∀ n : N, π (i n) = c (n : V))
    (surjective : Function.Surjective π)
    (factor : ∀ ω : Ω, ∃ n : N, ∃ h : H, ω = i n * (h : Ω))
    (kernel_le : π.ker ≤ H) : Data N ((H.map π).comap c) H where
  embed := i
  embed_injective := hi
  actionV := c
  actionOmega := π
  conjugationV := hc
  conjugationOmega := hπ
  action_embed := compatible
  cover := by
    intro v
    obtain ⟨ω, hω⟩ := surjective (c v)
    obtain ⟨n, h, hn⟩ := factor ω
    have hcv : c v = π (i n) * π (h : Ω) := by
      rw [← hω, hn, map_mul]
    have hu : (n : V)⁻¹ * v ∈ (H.map π).comap c := by
      change c ((n : V)⁻¹ * v) ∈ H.map π
      refine ⟨h, h.property, ?_⟩
      rw [map_mul, map_inv, ← compatible n, hcv]
      simp
    refine ⟨n, ⟨(n : V)⁻¹ * v, hu⟩, ?_⟩
    simp
  lower_compat := by
    intro n
    change c (n : V) ∈ H.map π ↔ i n ∈ H
    rw [← compatible n]
    change i n ∈ (H.map π).comap π ↔ i n ∈ H
    rw [Subgroup.comap_map_eq_self kernel_le]
  action_lift := by
    intro u
    obtain ⟨h, hh, heq⟩ := u.property
    exact ⟨⟨h, hh⟩, heq⟩

/-- Matching representatives in H, also normalized at the identity coset. -/
def targetRepresentative (q : V ⧸ N) : H := by
  classical
  exact if q = 1 then 1 else
    Classical.choose (D.action_lift (representative N U D.cover q))

@[simp] theorem targetRepresentative_one : D.targetRepresentative 1 = 1 := by
  classical
  simp [targetRepresentative]

theorem targetRepresentative_action (q : V ⧸ N) :
    D.actionOmega (D.targetRepresentative q : Ω) =
      D.actionV (representative N U D.cover q : V) := by
  classical
  by_cases h : q = 1
  · simp [h]
  · simpa only [targetRepresentative, if_neg h] using
      Classical.choose_spec (D.action_lift (representative N U D.cover q))

/-- The actual common lift. It is generally not a group homomorphism. -/
def lift (v : V) : Ω :=
  D.embed (normalPart N U D.cover v) *
    (D.targetRepresentative (QuotientGroup.mk' N v) : Ω)

@[simp] theorem lift_one : D.lift 1 = 1 := by
  simp [lift]

@[simp] theorem lift_representative (q : V ⧸ N) :
    D.lift (representative N U D.cover q : V) =
      (D.targetRepresentative q : Ω) := by
  rw [lift, normalPart_representative, map_one, one_mul, representative_quotient]

/-- Left N-equivariance follows from the uniquely determined normal coordinate. -/
theorem lift_mul_left (n : N) (v : V) :
    D.lift ((n : V) * v) = D.embed n * D.lift v := by
  have hn : QuotientGroup.mk' N (n : V) = 1 :=
    (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  simp only [lift, normalPart_mul_left, map_mul, hn, one_mul, mul_assoc]

/-- The defining formula on the unique transversal factorisation. -/
theorem lift_normal_representative (n : N) (q : V ⧸ N) :
    D.lift ((n : V) * (representative N U D.cover q : V)) =
      D.embed n * (D.targetRepresentative q : Ω) := by
  rw [D.lift_mul_left, D.lift_representative]

@[simp] theorem lift_normal (n : N) : D.lift (n : V) = D.embed n := by
  simpa using D.lift_mul_left n 1

/-- The constructed lift induces exactly the original conjugation action. -/
theorem lift_action (v : V) : D.actionOmega (D.lift v) = D.actionV v := by
  calc
    D.actionOmega (D.lift v) = D.actionV (normalPart N U D.cover v : V) *
        D.actionV (representative N U D.cover (QuotientGroup.mk' N v) : V) := by
      rw [lift, map_mul, D.action_embed, D.targetRepresentative_action]
    _ = D.actionV v := by rw [← map_mul, normalPart_factor]

/-- Right N-equivariance follows from action agreement and genuine conjugation. -/
theorem lift_mul_right (v : V) (n : N) :
    D.lift (v * (n : V)) = D.lift v * D.embed n := by
  have hvn : v * (n : V) = (D.actionV v n : V) * v := by
    rw [D.conjugationV]
    simp [mul_assoc]
  rw [hvn, D.lift_mul_left]
  have hc := D.conjugationOmega (D.lift v) n
  rw [D.lift_action] at hc
  rw [hc]
  simp [mul_assoc]

/-- The lift of the supplement lies in H, so the lower representation is defined. -/
theorem lift_mem_lower {v : V} (hv : v ∈ U) : D.lift v ∈ H := by
  apply H.mul_mem
  · apply (D.lower_compat (normalPart N U D.cover v)).mp
    exact U.mul_mem hv (U.inv_mem
      (representative N U D.cover (QuotientGroup.mk' N v)).property)
  · exact (D.targetRepresentative (QuotientGroup.mk' N v)).property

/-- Multiplicative defects lie in the actual action kernel. -/
theorem lift_defect_mem_kernel (v w : V) :
    D.lift v * D.lift w * (D.lift (v * w))⁻¹ ∈ D.actionOmega.ker := by
  change D.actionOmega (D.lift v * D.lift w * (D.lift (v * w))⁻¹) = 1
  rw [map_mul, map_mul, map_inv, D.lift_action, D.lift_action, D.lift_action,
    map_mul, mul_inv_cancel]

/-- A constructed witness for both identities of `red:common-lift`, together
with normalization, action agreement, and the lower-subgroup condition. -/
theorem exists_commonLift : ∃ x : V → Ω,
    x 1 = 1 ∧
    (∀ n : N, ∀ v : V, x ((n : V) * v) = D.embed n * x v) ∧
    (∀ v : V, ∀ n : N, x (v * (n : V)) = x v * D.embed n) ∧
    (∀ v : V, D.actionOmega (x v) = D.actionV v) ∧
    (∀ v ∈ U, x v ∈ H) :=
  ⟨D.lift, D.lift_one, D.lift_mul_left, D.lift_mul_right, D.lift_action,
    fun _ hv => D.lift_mem_lower hv⟩

end Data
end
end Feit.CommonLift
