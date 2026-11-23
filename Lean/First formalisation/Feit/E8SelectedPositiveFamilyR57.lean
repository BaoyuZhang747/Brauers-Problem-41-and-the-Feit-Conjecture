import Feit.FiniteExtremeRayExhaustionR17

/-! Compare the SAME selected finite positive family with an original
canonical simple family. The existing extreme-ray exhaustion theorem does
the ray argument; linear independence supplies the reverse inclusion.
The actual root dictionary, reducedness and positive functional must be
supplied at the original application. No root system is classified here. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.E8SelectedPositiveFamilyR57
open PositiveExtremeRayR17 FinitePositiveConeGeneratorsR17

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A complete selected positive family is the given canonical simple family,
when both refer to the same reduced positive set. -/
theorem selected_eq_canonical (S : Set V) (T A : Finset V)
    (hAS : ∀ a ∈ A, a ∈ S)
    (hlinA : LinearIndepOn ℚ (fun x : V => x) (A : Set V))
    (hext : ∀ t ∈ T, ExtremePositiveRay S t)
    (hgenT : ∀ x ∈ S, NonnegativeCombination T x)
    (hgenA : ∀ x ∈ S, NonnegativeCombination A x)
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ x ∈ S, 0 < f x)
    (hreduced : ∀ x ∈ S, ∀ y ∈ S, ∀ c : ℚ, 0 < c → x = c • y → x = y) :
    T = A := by
  have hTA : T ⊆ A := by
    intro t ht
    obtain ⟨a, ha, c, hc, hta⟩ :=
      FiniteExtremeRayExhaustionR17.exists_generator_positive_ray
        hAS (hext t ht) (hgenA t (hext t ht).1) f hf
    have heq : t = a := hreduced t (hext t ht).1 a (hAS a ha) c hc hta
    exact heq.symm ▸ ha
  apply Finset.Subset.antisymm hTA
  intro a ha
  by_contra hnot
  apply hlinA.notMem_span ha
  obtain ⟨c, _, hsum⟩ := hgenT a (hAS a ha)
  have hmem : (∑ t ∈ T, c t • t) ∈
      Submodule.span ℚ ((fun x : V => x) '' ((A : Set V) \ {a})) := by
    apply Submodule.sum_mem
    intro t ht
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨t, ⟨hTA ht, ?_⟩, rfl⟩
    intro hta
    have heq : t = a := hta
    exact hnot (heq ▸ ht)
  exact hsum ▸ hmem

end Feit.E8SelectedPositiveFamilyR57
