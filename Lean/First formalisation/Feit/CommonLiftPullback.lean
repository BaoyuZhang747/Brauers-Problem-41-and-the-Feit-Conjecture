import Feit.CommonLift

/-!
# Common-lift data from the actual action image

Source: pinned round-08 final-release-e `parts/reduction.tex`, `red:common-lift`.
The manuscript's upper action maps onto its specified action image A, which
need not be the entire automorphism group of N. This constructor only asks
that the actions realized by V occur in the upper action image. It derives
the supplement, intersection compatibility, and matching lower action lifts.
The stronger earlier constructor remains available but is not required here.
-/

namespace Feit.CommonLift.Data

noncomputable section

variable {V Ω : Type*} [Group V] [Group Ω]
variable {N : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- Construct the common-lift inputs using only the action image needed by V.
In particular, the upper action need not surject onto all of `MulAut N`. -/
def ofPullbackOnImage (i : N →* Ω) (hi : Function.Injective i)
    (c : V →* MulAut N) (π : Ω →* MulAut N)
    (hc : ∀ (v : V) (n : N), (c v n : V) = v * (n : V) * v⁻¹)
    (hπ : ∀ (ω : Ω) (n : N), i (π ω n) = ω * i n * ω⁻¹)
    (compatible : ∀ n : N, π (i n) = c (n : V))
    (image : ∀ v : V, c v ∈ π.range)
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
    obtain ⟨ω, hω⟩ := image v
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

/-- Inclusion of action ranges is sufficient for the pointwise constructor input. -/
theorem actions_mem_range_of_range_le (c : V →* MulAut N) (π : Ω →* MulAut N)
    (h : c.range ≤ π.range) : ∀ v : V, c v ∈ π.range := by
  intro v
  exact h ⟨v, rfl⟩

end
end Feit.CommonLift.Data
