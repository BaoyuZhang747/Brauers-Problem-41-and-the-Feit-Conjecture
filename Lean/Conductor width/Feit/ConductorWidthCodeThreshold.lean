import Feit.ConductorWidthCodeSimplex
import Feit.ConductorWidthAveragingLinear
import Mathlib.Tactic.FinCases

/-! # Binary extremality forces the simplex point set

Projecting along a missing sum preserves every selected point as a nonzero
point and merges two distinct points. The strict averaging theorem on that
quotient then contradicts extremality.
-/

noncomputable section
namespace Feit.ConductorWidth.Code

variable {V : Type*} [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V]

local instance finiteVectors : Finite V := Module.finite_of_finite F₂

private theorem binary_scalar (c : F₂) : c = 0 ∨ c = 1 := by
  change (c : Fin 2) = 0 ∨ (c : Fin 2) = 1
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem binary_add_self (v : V) : v + v = 0 := by
  have h : (1 + 1 : F₂) = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun c : F₂ => c • v) h

def UndetectedBelow (s : Finset V) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n < k → ∀ f : Fin n → Module.Dual F₂ V,
    ¬ (∀ v ∈ s, ∃ j, f j v ≠ 0)

theorem threshold_card (s : Finset V) (hs : 0 ∉ s) (k : ℕ)
    (hcard : s.card ≤ 2 ^ k - 1) (hext : UndetectedBelow s k) :
    s.card = 2 ^ k - 1 := by
  apply le_antisymm hcard
  by_contra h
  obtain ⟨n, f, hn, hf⟩ := cover_nonzero_vectors_below_power (K := F₂) s hs
    (Nat.lt_of_not_ge h)
  exact hext n hn f hf

theorem threshold_add_closed (s : Finset V) (hs : 0 ∉ s) (k : ℕ)
    (hcard : s.card ≤ 2 ^ k - 1) (hext : UndetectedBelow s k)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : a + b ∈ s := by
  classical
  by_contra hsum
  let L := Submodule.span F₂ ({a + b} : Set V)
  let q := L.mkQ
  have nonzero (x : V) (hx : x ∈ s) : q x ≠ 0 := by
    intro hz
    have hm : x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    rcases binary_scalar c with rfl | rfl
    · have hx0 : x = 0 := by simpa using hc.symm
      exact hs (hx0 ▸ hx)
    · have hxeq : x = a + b := by simpa using hc.symm
      exact hsum (hxeq ▸ hx)
  have merged : q a = q b := by
    have hz : q (a + b) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr
      (Submodule.subset_span (Set.mem_singleton (a + b)))
    have h := congrArg (fun x => x + q b) hz
    simpa only [map_add, add_assoc, binary_add_self, add_zero, zero_add] using h
  have hlt : (s.image q).card < s.card := by
    apply lt_of_le_of_ne (Finset.card_image_le) 
    intro he
    have hi := Finset.card_image_iff.mp he
    exact hab (hi ha hb merged)
  have zero_missing : 0 ∉ s.image q := by
    rintro hz
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hz
    exact nonzero x hx heq
  obtain ⟨n, f, hn, hf⟩ := cover_nonzero_vectors_below_power (K := F₂)
    (s.image q) zero_missing (hlt.trans_le hcard)
  apply hext n hn (fun j => (f j).comp q)
  intro x hx
  exact hf (q x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem threshold_subspace (s : Finset V) (hs : 0 ∉ s) (k : ℕ)
    (hcard : s.card ≤ 2 ^ k - 1) (hext : UndetectedBelow s k) :
    ∃ U : Submodule F₂ V, (∀ v : V, v ∈ U ↔ v ∈ s ∨ v = 0) ∧
      Module.finrank F₂ U = k := by
  classical
  let U : Submodule F₂ V := {
    carrier := {v | v ∈ s ∨ v = 0}
    zero_mem' := Or.inr rfl
    add_mem' := by
      intro x y hx hy
      change x ∈ s ∨ x = 0 at hx
      change y ∈ s ∨ y = 0 at hy
      change x + y ∈ s ∨ x + y = 0
      rcases hx with hx | rfl
      · rcases hy with hy | rfl
        · by_cases hxy : x = y
          · subst y
            exact Or.inr (binary_add_self x)
          · exact Or.inl (threshold_add_closed s hs k hcard hext hx hy hxy)
        · simpa only [add_zero] using (Or.inl hx : x ∈ s ∨ x = 0)
      · simpa using hy
    smul_mem' := by
      intro c x hx
      rcases binary_scalar c with rfl | rfl
      · simp
      · simpa using hx }
  have hU : Nat.card U = s.card + 1 := by
    let e : U ≃ {x // x ∈ insert 0 s} := {
      toFun := fun x => ⟨x, Finset.mem_insert.mpr
        (show (x : V) ∈ s ∨ (x : V) = 0 from x.property).symm⟩
      invFun := fun x => ⟨x, by
        change (x : V) ∈ s ∨ (x : V) = 0
        exact (Finset.mem_insert.mp x.property).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_insert_of_notMem hs]
  refine ⟨U, fun _ => Iff.rfl, ?_⟩
  have heq := threshold_card s hs k hcard hext
  have hpow : 2 ^ Module.finrank F₂ U = 2 ^ k := by
    have hc : Nat.card U = 2 ^ Module.finrank F₂ U := by
      rw [Module.natCard_eq_pow_finrank (K := F₂)]
      simp [F₂, ZMod.card]
    rw [← hc, hU, heq, Nat.sub_add_cancel]
    exact Nat.one_le_pow _ _ (by decide)
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow

end Feit.ConductorWidth.Code
