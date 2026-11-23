import Feit.ConductorWidthOuterCentralizer

/-! # Centralizer of the literal product inclusion into a subgroup

This form applies directly to the code construction's `normalMap`.
The coordinate equality is the actual inclusion formula, not a centralizer
or generation assumption.
-/

namespace Feit.ConductorWidth

theorem centralizer_range_product_inclusion_eq_bot
    {I : Type*} (A : I → Type*) [∀ i, Group (A i)]
    (N : ∀ i, Subgroup (A i)) (G : Subgroup (∀ i, A i))
    (j : (∀ i, N i) →* G)
    (hj : ∀ n i, ((j n : G) : ∀ i, A i) i = (n i : A i))
    (hc : ∀ i, Subgroup.centralizer (N i : Set (A i)) = ⊥) :
    Subgroup.centralizer (j.range : Set G) = ⊥ := by
  classical
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  apply Subtype.ext
  funext i
  have hi : ((g : G) : ∀ i, A i) i ∈ Subgroup.centralizer (N i : Set (A i)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    let n : ∀ i, N i := Pi.mulSingle i ⟨x, hx⟩
    have h := Subgroup.mem_centralizer_iff.mp hg (j n) ⟨n, rfl⟩
    have hh := congrArg (fun a : G => ((a : ∀ i, A i) i)) h
    change ((j n : G) : ∀ i, A i) i * (g : ∀ i, A i) i =
      (g : ∀ i, A i) i * ((j n : G) : ∀ i, A i) i at hh
    simpa only [hj, n, Pi.mulSingle_eq_same] using hh
  rw [hc i] at hi
  exact hi

end Feit.ConductorWidth
