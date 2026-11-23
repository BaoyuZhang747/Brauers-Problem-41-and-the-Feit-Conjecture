import Feit.E6SplitGraphFieldRangeR43

/-! The original Borel and full graph-field actor subgroup, on the same
semidirect-product carrier used by the E6 upper representation. Base-group
factorisation and properness yield the full ambient supplement/properness.
Stability under all actors is derived from the two original generators. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalBorelAmbientR44
open E6SplitGraphFieldRangeR43
variable {G O : Type*} [Group G] [Group O]

def lower (a : O →* MulAut G) (B : Subgroup G)
    (hB : ∀ o b, b ∈ B → a o b ∈ B) : Subgroup (G ⋊[a] O) where
  carrier := {x | x.left ∈ B}
  one_mem' := B.one_mem
  mul_mem' hx hy := B.mul_mem hx (hB _ _ hy)
  inv_mem' hx := hB _ _ (B.inv_mem hx)

@[simp] theorem mem_lower (a : O →* MulAut G) (B : Subgroup G)
    (hB : ∀ o b, b ∈ B → a o b ∈ B) (x : G ⋊[a] O) :
    x ∈ lower a B hB ↔ x.left ∈ B := Iff.rfl

theorem cover (a : O →* MulAut G) (S B : Subgroup G)
    (hB : ∀ o b, b ∈ B → a o b ∈ B)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g) :
    S.map (SemidirectProduct.inl : G →* G ⋊[a] O) ⊔ lower a B hB = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨s, hs, b, hb, he⟩ := hcover x.left
  have hx : (SemidirectProduct.inl s : G ⋊[a] O) * ⟨b, x.right⟩ = x := by
    apply SemidirectProduct.ext
    · simpa using he
    · simp
  rw [← hx]
  exact (S.map SemidirectProduct.inl ⊔ lower a B hB).mul_mem
    ((show S.map (SemidirectProduct.inl : G →* G ⋊[a] O) ≤
      S.map SemidirectProduct.inl ⊔ lower a B hB from le_sup_left) ⟨s, hs, rfl⟩)
    ((show lower a B hB ≤ S.map SemidirectProduct.inl ⊔ lower a B hB
      from le_sup_right) hb)

theorem proper (a : O →* MulAut G) (S B : Subgroup G)
    (hB : ∀ o b, b ∈ B → a o b ∈ B) (hproper : S ⊓ B < S) :
    S.map (SemidirectProduct.inl : G →* G ⋊[a] O) ⊓ lower a B hB <
      S.map (SemidirectProduct.inl : G →* G ⋊[a] O) := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply ne_of_lt hproper
  apply inf_eq_left.mpr
  intro s hs
  have hin : (SemidirectProduct.inl s : G ⋊[a] O) ∈
      S.map SemidirectProduct.inl ⊓ lower a B hB := by
    rw [he]
    exact ⟨s, hs, rfl⟩
  exact hin.2

private theorem pow_preserves (B : Subgroup G) (u : MulAut G)
    (hu : ∀ b ∈ B, u b ∈ B) (n : ℕ) : ∀ b ∈ B, (u ^ n) b ∈ B := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [pow_succ']
    exact hu _ (ih b hb)

theorem original_actor_stability (B : Subgroup G) (gamma phi : MulAut G)
    (f : ℕ) [NeZero f] (hg : gamma ^ 2 = 1) (hp : phi ^ f = 1)
    (hgp : Commute gamma phi)
    (hgammaB : ∀ b ∈ B, gamma b ∈ B) (hphiB : ∀ b ∈ B, phi b ∈ B) :
    ∀ o b, b ∈ B → productHom 2 f gamma phi hg hp hgp o b ∈ B := by
  intro o b hb
  change (FixedFrobeniusRestrictionR6.cyclicHom 2 gamma hg o.1 *
    FixedFrobeniusRestrictionR6.cyclicHom f phi hp o.2) b ∈ B
  rw [cyclicHom_val, cyclicHom_val]
  exact pow_preserves B gamma hgammaB _ _ (pow_preserves B phi hphiB _ b hb)

end Feit.E6OriginalBorelAmbientR44
