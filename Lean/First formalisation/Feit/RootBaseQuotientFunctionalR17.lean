import Feit.RootBaseSpanSignsR15

/-! An actual rational functional on the quotient by a simple-root span.
It is strictly positive on every positive root outside that span. Only the
independent original base is used; its span need not be the ambient space. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.RootBaseQuotientFunctionalR17
open RootBaseSpanSignsR15

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} (b : P.Base)

theorem exists_prescribed_base_values (c : I → ℚ) :
    ∃ g : X →ₗ[ℚ] ℚ, ∀ i ∈ b.support, g (P.root i) = c i := by
  let v : b.support → X := fun i => P.root i
  have hv : LinearIndependent ℚ v := b.linearIndepOn_root
  let f : Submodule.span ℚ (Set.range v) →ₗ[ℚ] ℚ :=
    (Finsupp.linearCombination ℚ (fun i : b.support => c i)).comp hv.repr
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨g, ?_⟩
  intro i hi
  let x : Submodule.span ℚ (Set.range v) :=
    ⟨P.root i, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
  have hx := congrArg (fun l : Submodule.span ℚ (Set.range v) →ₗ[ℚ] ℚ => l x) hg
  change g (P.root i) =
    Finsupp.linearCombination ℚ (fun j : b.support => c j) (hv.repr x) at hx
  rw [hv.repr_eq_single ⟨i, hi⟩ x rfl, Finsupp.linearCombination_single,
    one_smul] at hx
  exact hx

theorem exists_positive_quotient_functional (J : Finset I) (hJ : J ⊆ b.support) :
    ∃ f : (X ⧸ Submodule.span ℚ (P.root '' (J : Set I))) →ₗ[ℚ] ℚ,
      ∀ a : I, b.IsPos a →
        P.root a ∉ Submodule.span ℚ (P.root '' (J : Set I)) →
        0 < f (Submodule.Quotient.mk (P.root a)) := by
  obtain ⟨g, hg⟩ := exists_prescribed_base_values b (fun i => if i ∈ J then 0 else 1)
  have hkill : Submodule.span ℚ (P.root '' (J : Set I)) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change i ∈ J at hi
    change g (P.root i) = 0
    rw [hg i (hJ hi), if_pos hi]
  refine ⟨(Submodule.span ℚ (P.root '' (J : Set I))).liftQ g hkill, ?_⟩
  intro a ha hout
  change 0 < g (P.root a)
  obtain ⟨c, hc, hcp, _⟩ := exists_signed_expansion b a
  obtain ⟨i, hi, hiJ, hci⟩ := exists_nonzero_off_span b J a c hc hout
  have heval : g (P.root a) = ∑ j ∈ b.support, if j ∈ J then 0 else c j := by
    rw [hc, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul, hg j hj]
    split_ifs <;> simp
  rw [heval]
  apply Finset.sum_pos'
  · intro j hj
    split_ifs
    · exact le_rfl
    · exact hcp ha j
  · refine ⟨i, hi, ?_⟩
    rw [if_neg hiJ]
    exact lt_of_le_of_ne (hcp ha i) hci.symm

end Feit.RootBaseQuotientFunctionalR17
