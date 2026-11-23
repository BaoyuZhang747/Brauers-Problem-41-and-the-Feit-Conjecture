import Feit.ConductorWidthCentralQuadratic

/-! The explicit central quadratic character is the unique nontrivial
self-inverse complex character of the actual norm-one cyclic group. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitary
open ConductorWidth

theorem hom_eq_of_cyclic_generator {G : Type*} [Group G] {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (χ ψ : G →* ℂˣ) (he : χ g = ψ g) : χ = ψ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [map_zpow, map_zpow, he]

variable (q : ℕ) [Fact q.Prime]

theorem centralQuadratic_generator (hq : Admissible q) {g : normOne q}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : centralQuadratic q hq g = -1 := by
  have hs : (centralQuadratic q hq g : ℂ) ^ 2 = 1 :=
    congrArg Units.val (centralQuadratic_sq q hq g)
  rcases sq_eq_one_iff.mp hs with hp | hn
  · exact False.elim (centralQuadratic_ne_one q hq
      (hom_eq_of_cyclic_generator hg _ 1 (Units.ext hp)))
  · exact Units.ext hn

theorem self_inverse_eq_one_or_centralQuadratic (hq : Admissible q)
    (χ : normOne q →* ℂˣ) (hχ : χ⁻¹ = χ) : χ = 1 ∨ χ = centralQuadratic q hq := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := normOne q)
  have hi : (χ g)⁻¹ = χ g := congrArg (fun f : normOne q →* ℂˣ => f g) hχ
  have hs : (χ g : ℂ) ^ 2 = 1 := by
    have hh : χ g * χ g = 1 := by
      calc
        χ g * χ g = (χ g)⁻¹ * χ g := congrArg (fun x => x * χ g) hi.symm
        _ = 1 := inv_mul_cancel _
    simpa only [pow_two, Units.val_mul, Units.val_one] using congrArg Units.val hh
  rcases sq_eq_one_iff.mp hs with hp | hn
  · exact Or.inl (hom_eq_of_cyclic_generator hg χ 1 (Units.ext hp))
  · apply Or.inr
    apply hom_eq_of_cyclic_generator hg
    rw [centralQuadratic_generator q hq hg]
    exact Units.ext hn

theorem centralQuadratic_order (hq : Admissible q) : orderOf (centralQuadratic q hq) = 2 := by
  apply orderOf_eq_prime ?_ (centralQuadratic_ne_one q hq)
  apply MonoidHom.ext
  intro z
  exact centralQuadratic_sq q hq z

end Feit.ConductorWidthUnitary
