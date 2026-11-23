import Feit.E8NonsplitOriginalCensusR51

/-! Reality of the SAME centralizer unipotent character is derived from
rational characters on its actual adjoint A/D5 factors. The central quotient
need not be surjective on finite points. The published unipotent pullback
bijection supplies the literal product-value identity on the original
centralizer, using the actual factor fixed groups even for Frobenius cycles. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8OddInertiaOriginalRealLabelsR51

theorem original_unipotent_real
    {C I : Type*} [Group C] [Fintype I]
    (G : I → Type*) [∀ i, Group (G i)]
    (pi : C →* (∀ i, G i)) (nu : Irr C) (rho : ∀ i, Irr (G i))
    (hvalue : ∀ x, nu x = ∏ i, rho i (pi x i))
    (hrational : ∀ i x, ∃ r : ℚ, rho i x = (r : ℂ)) :
    ∀ x, star (nu x) = nu x := by
  intro x
  rw [hvalue, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨r, hr⟩ := hrational i (pi x i)
  simp only [hr, star_ratCast]

end Feit.E8OddInertiaOriginalRealLabelsR51
