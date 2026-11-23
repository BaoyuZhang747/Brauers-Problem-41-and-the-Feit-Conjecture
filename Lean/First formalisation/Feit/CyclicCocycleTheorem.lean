import Feit.ScalarCocyclePrimaryPointwise
import Feit.TwoPrimaryUnitSubgroups

/-!
# The cyclic-cocycle lemma

The full algebraic statement of `exc:cyclic-cocycle`: twice a pointwise
coboundary is a coboundary; a cyclic two-primary action or a subgroup
with the same two-primary image and a global restriction constant kills
the obstruction. All primary unit-group and CRT steps are constructed.
-/

noncomputable section
namespace Feit.ScalarCocycle

variable {Γ : Type*} [CommGroup Γ] [Finite Γ]

def twoPrimaryReduction (n : ℕ) : ZMod n →+* ZMod (2 ^ n.factorization 2) :=
  ZMod.castHom (Nat.ordProj_dvd n 2) _

theorem odd_primary_isCoboundary {n : ℕ}
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (p : n.primeFactors) (hp2 : (p : ℕ) ≠ 2) :
    IsCoboundary (mapAction (primaryReduction n p) u) ((primaryReduction n p) ∘ a) := by
  let := TwoPrimaryUnitSubgroups.odd_primary_subgroup_isCyclic
    (Nat.prime_of_mem_primeFactors p.property) hp2 (n.factorization p)
    (mapAction (primaryReduction n p) u).range
  exact isCoboundary_of_cyclic_range _ _
    (map_isCocycle _ u a ha) (map_isPointwiseCoboundary _ u a hp)

/-- The cohomology class has order dividing two, stated as a literal
single coboundary constant for twice the cocycle. -/
theorem cyclic_cocycle_twice {n : ℕ}
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a) :
    IsCoboundary u (fun σ => 2 * a σ) := by
  by_cases hn : n = 0
  · subst n
    exact twice_isCoboundary_of_isCoboundary u a (isCoboundary_of_cyclic_range u a ha hp)
  apply twice_isCoboundary_of_primary hn u a
  intro p
  by_cases hp2 : (p : ℕ) = 2
  · rcases p with ⟨p, hpm⟩
    dsimp at hp2
    subst p
    let φ := primaryReduction n ⟨2, hpm⟩
    let v := mapAction φ u
    let b := φ ∘ a
    have hb : IsCocycle v b := map_isCocycle φ u a ha
    have hbp : IsPointwiseCoboundary v b := map_isPointwiseCoboundary φ u a hp
    rcases TwoPrimaryUnitSubgroups.isCyclic_or_neg_one_mem (n.factorization 2) v.range with hc | hm
    · let := hc
      exact twice_isCoboundary_of_isCoboundary v b (isCoboundary_of_cyclic_range v b hb hbp)
    · obtain ⟨δ, hδ⟩ := hm
      have hv : (v δ : ZMod (2 ^ n.factorization 2)) = -1 :=
        congrArg (fun x : (ZMod (2 ^ n.factorization 2))ˣ => (x : ZMod (2 ^ n.factorization 2))) hδ
      exact twice_isCoboundary_of_neg_one v b hb hbp δ hv
  · exact twice_isCoboundary_of_isCoboundary _ _ (odd_primary_isCoboundary u a ha hp p hp2)

/-- Clause (i): cyclicity is required only of the actual two-primary image. -/
theorem cyclic_cocycle_of_two_primary_cyclic {n : ℕ}
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (hcyc : IsCyclic (mapAction (twoPrimaryReduction n) u).range) :
    IsCoboundary u a := by
  by_cases hn : n = 0
  · subst n
    exact isCoboundary_of_cyclic_range u a ha hp
  apply isCoboundary_of_primary hn u a
  intro p
  by_cases hp2 : (p : ℕ) = 2
  · rcases p with ⟨p, hpm⟩
    dsimp at hp2
    subst p
    let : IsCyclic (mapAction (primaryReduction n ⟨2, hpm⟩) u).range := hcyc
    exact isCoboundary_of_cyclic_range _ _
      (map_isCocycle _ u a ha) (map_isPointwiseCoboundary _ u a hp)
  · exact odd_primary_isCoboundary u a ha hp p hp2

/-- Clause (ii): every two-primary action has a lift in the subgroup on
which the original cocycle has one coboundary constant. -/
theorem cyclic_cocycle_of_subgroup {n : ℕ}
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
    (ha : IsCocycle u a) (hp : IsPointwiseCoboundary u a)
    (Δ : Subgroup Γ)
    (himage : ∀ σ, ∃ δ : Δ,
      mapAction (twoPrimaryReduction n) u δ = mapAction (twoPrimaryReduction n) u σ)
    (hΔ : ∃ c : ZMod n, ∀ δ : Δ, a δ = ((u δ : ZMod n) - 1) * c) :
    IsCoboundary u a := by
  by_cases hn : n = 0
  · subst n
    exact isCoboundary_of_cyclic_range u a ha hp
  apply isCoboundary_of_primary hn u a
  intro p
  by_cases hp2 : (p : ℕ) = 2
  · rcases p with ⟨p, hpm⟩
    dsimp at hp2
    subst p
    apply isCoboundary_of_subgroup_action_image _ _
      (map_isCocycle _ u a ha) (map_isPointwiseCoboundary _ u a hp) Δ himage
    obtain ⟨c, hc⟩ := hΔ
    refine ⟨primaryReduction n ⟨2, hpm⟩ c, fun δ => ?_⟩
    change primaryReduction n ⟨2, hpm⟩ (a δ) = _
    rw [hc δ, map_mul, map_sub, map_one]
    rfl
  · exact odd_primary_isCoboundary u a ha hp p hp2

end Feit.ScalarCocycle
