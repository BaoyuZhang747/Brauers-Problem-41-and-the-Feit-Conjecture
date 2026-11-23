import Feit.NormalInductionCriterion

/-!
# Restriction of an induction across a product of subgroups

For `G = H Z` with `H` normal, the literal finite-sum induction of an
ordinary character of `H`, restricted to `Z`, is induction from `H ∩ Z`.
The proof constructs the repeated-factorization bijection and counts its
fibres; no Mackey formula is supplied as a hypothesis.

This is the restriction step used in `red:normal-base` of the pinned
round-08 manuscript, including its final centralizer comparison.
-/

noncomputable section

namespace Feit.MackeyRestriction

open scoped BigOperators Classical
open NormalInductionCriterion

variable {G : Type*} [Group G] (H Z : Subgroup G)

/-- Each factorization in `Z H` repeats exactly once for every element of
the actual intersection, represented as the subgroup `H.subgroupOf Z`. -/
theorem sum_product_factorizations [Fintype G] {F : Type*} [CommRing F]
    (cover : ∀ g : G, ∃ z : Z, ∃ h : H, g = (z : G) * (h : G)) (f : G → F) :
    (∑ z : Z, ∑ h : H, f ((z : G) * (h : G))) =
      (Nat.card (H.subgroupOf Z) : F) * ∑ g : G, f g := by
  classical
  choose z h hz using cover
  let c (p : Z × H) : H.subgroupOf Z :=
    ⟨(z ((p.1 : G) * (p.2 : G)))⁻¹ * p.1, by
      change ((z ((p.1 : G) * (p.2 : G)) : G)⁻¹ * (p.1 : G)) ∈ H
      have he : ((z ((p.1 : G) * (p.2 : G)) : G)⁻¹ * (p.1 : G)) =
          (h ((p.1 : G) * (p.2 : G)) : G) * (p.2 : G)⁻¹ := by
        have hh := hz ((p.1 : G) * (p.2 : G))
        calc
          _ = ((z ((p.1 : G) * (p.2 : G)) : G)⁻¹ *
              ((p.1 : G) * (p.2 : G))) * (p.2 : G)⁻¹ := by group
          _ = ((z ((p.1 : G) * (p.2 : G)) : G)⁻¹ *
              ((z ((p.1 : G) * (p.2 : G)) : G) *
                (h ((p.1 : G) * (p.2 : G)) : G))) * (p.2 : G)⁻¹ :=
            congrArg (fun t => (z ((p.1 : G) * (p.2 : G)) : G)⁻¹ * t *
              (p.2 : G)⁻¹) hh
          _ = _ := by group
      rw [he]
      exact H.mul_mem (h _).property (H.inv_mem p.2.property)⟩
  let E : (Z × H) ≃ (G × H.subgroupOf Z) :=
    { toFun := fun p => ⟨(p.1 : G) * (p.2 : G), c p⟩
      invFun := fun q =>
        ⟨z q.1 * (q.2 : Z),
          ⟨((q.2 : Z) : G)⁻¹ * (h q.1 : G),
            H.mul_mem (H.inv_mem q.2.property) (h q.1).property⟩⟩
      left_inv := by
        intro p
        apply Prod.ext
        · apply Subtype.ext
          change (z ((p.1 : G) * (p.2 : G)) : G) *
            ((z ((p.1 : G) * (p.2 : G)) : G)⁻¹ * (p.1 : G)) = _
          group
        · apply Subtype.ext
          change (((z ((p.1 : G) * (p.2 : G)) : G)⁻¹ * (p.1 : G))⁻¹ *
            (h ((p.1 : G) * (p.2 : G)) : G)) = _
          have hh := hz ((p.1 : G) * (p.2 : G))
          calc
            _ = (p.1 : G)⁻¹ * ((z ((p.1 : G) * (p.2 : G)) : G) *
                (h ((p.1 : G) * (p.2 : G)) : G)) := by group
            _ = _ := by rw [← hh]; group
      right_inv := by
        rintro ⟨g, d⟩
        have he : ((z g * (d : Z) : Z) : G) *
            (((d : Z) : G)⁻¹ * (h g : G)) = g := by
          simpa only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] using (hz g).symm
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          apply Subtype.ext
          change (z (((z g * (d : Z) : Z) : G) *
            (((d : Z) : G)⁻¹ * (h g : G))) : G)⁻¹ *
              ((z g * (d : Z) : Z) : G) = ((d : Z) : G)
          rw [he]
          simp }
  have he := Fintype.sum_equiv E
    (fun p : Z × H => f ((p.1 : G) * (p.2 : G)))
    (fun q : G × H.subgroupOf Z => f q.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Finset.mul_sum] using he

variable [hH : H.Normal]

/-- Weighted conjugacy sums over `G = H Z` reduce to sums over `Z`, with
the multiplicity forced by the actual subgroup intersection. -/
theorem sum_character_conjugates [Fintype G]
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (χ : OrdinaryIrreducibleCharacter H) (n : H) :
    (Nat.card (H.subgroupOf Z) : ℂ) *
        (∑ x : G, χ.character (normalConjugation H x n)) =
      (Nat.card H : ℂ) * ∑ z : Z, χ.character (normalConjugation H (z : G) n) := by
  rw [← sum_product_factorizations H Z (factor_reverse H Z cover)]
  have hv (z : Z) (h : H) :
      χ.character (normalConjugation H ((z : G) * (h : G)) n) =
        χ.character (normalConjugation H (z : G) n) := by
    exact congrFun (conjugate_character_mul_right H χ (z : G) h) n
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Finset.mul_sum]

/-- The single-product Mackey formula, proved for actual ordinary
characters from the defining induction sums. -/
theorem restrict_induced_character [Finite G]
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (χ : OrdinaryIrreducibleCharacter H) (z : Z) :
    inducedCharacterFunction H χ.character (z : G) =
      inducedCharacterFunction (H.subgroupOf Z)
        (fun c => χ.character ⟨((c : Z) : G), c.property⟩) z := by
  classical
  let : Fintype G := Fintype.ofFinite G
  change inducedCharacterFunctionOver H χ.character (z : G) =
    inducedCharacterFunctionOver (H.subgroupOf Z)
      (fun c => χ.character ⟨((c : Z) : G), c.property⟩) z
  by_cases hz : (z : G) ∈ H
  · let n : H := ⟨(z : G), hz⟩
    let c : H.subgroupOf Z := ⟨z, hz⟩
    change inducedCharacterFunctionOver H χ.character (n : G) =
      inducedCharacterFunctionOver (H.subgroupOf Z)
        (fun d => χ.character ⟨((d : Z) : G), d.property⟩) (c : Z)
    rw [induced_restriction, induced_restriction]
    have he := sum_character_conjugates H Z cover χ n
    have hc : (Nat.card (H.subgroupOf Z) : ℂ) ≠ 0 := induction_denominator_ne_zero _
    have hh : (Nat.card H : ℂ) ≠ 0 := induction_denominator_ne_zero _
    have hs : (∑ x : Z, χ.character
        ⟨((normalConjugation (H.subgroupOf Z) x c : Z) : G),
          (normalConjugation (H.subgroupOf Z) x c).property⟩) =
        ∑ x : Z, χ.character (normalConjugation H (x : G) n) := by
      rfl
    rw [hs]
    field_simp
    simpa only [mul_comm] using he
  · rw [induced_off_normal H _ _ hz,
      induced_off_normal (H.subgroupOf Z) _ z hz]

/-- A scalar restriction on the intersection gives the literal induced
restriction used to place the induced character above `Ind_C^Z ν`. -/
theorem restrict_induced_of_scalar_restriction [Finite G]
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (χ : OrdinaryIrreducibleCharacter H) (ν : H.subgroupOf Z → ℂ) (e : ℂ)
    (restriction : ∀ c : H.subgroupOf Z,
      χ.character ⟨((c : Z) : G), c.property⟩ = e * ν c) (z : Z) :
    inducedCharacterFunction H χ.character (z : G) =
      e * inducedCharacterFunction (H.subgroupOf Z) ν z := by
  rw [restrict_induced_character H Z cover χ z]
  simp_rw [restriction]
  exact inducedCharacterFunctionOver_mul _ _ _ _

end Feit.MackeyRestriction
