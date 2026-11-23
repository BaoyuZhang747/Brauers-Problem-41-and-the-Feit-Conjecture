import Feit.CyclicNormCarrierLine

/-! Coefficient returns and value bounds for the actual cyclic norm carrier line. -/

noncomputable section
namespace Feit.CyclicNormCarrier
variable {A : Type*} [Group A] [Finite A] (N M : Subgroup A) [N.Normal] (h : A)
  (hMN : M ≤ N) (hc : h ∈ Subgroup.centralizer (M : Set A))
  (hp : h ^ period N h ∈ M)

include hMN hc hp in
theorem line_hom_ext (Y T : carrier M h →* ℂˣ)
    (hM : ∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) =
      T (Subgroup.inclusion (le_carrier M h) m))
    (hh : Y (generator M h) = T (generator M h)) : Y = T := by
  letI := normal_in_carrier M h hc
  apply CyclicQuotientActionExtension.hom_ext (M.subgroupOf (carrier M h)) (generator M h)
    (quotient_generator N M h hMN hc hp)
  · apply MonoidHom.ext
    intro m
    exact hM (Subgroup.subgroupOfEquivOfLe (le_carrier M h) m)
  · exact hh

/-- The coefficient return is forced by its values on M and the chosen generator. -/
theorem line_coefficient_return (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩)
    (σ : ℂˣ →* ℂˣ) (ℓ : A ⧸ N →* ℂˣ)
    (hσβ : ∀ m : M, σ (β m) = β m)
    (hσc : σ c = ℓ (QuotientGroup.mk' N h) * c) :
    σ.comp (line N M h hMN hc hp β c hβ) =
      (ℓ.comp ((QuotientGroup.mk' N).comp (carrier M h).subtype)) *
        line N M h hMN hc hp β c hβ := by
  apply line_hom_ext N M h hMN hc hp
  · intro m
    have hm : QuotientGroup.mk' N (m : A) = 1 := (QuotientGroup.eq_one_iff _).mpr (hMN m.property)
    change σ (line N M h hMN hc hp β c hβ (Subgroup.inclusion (le_carrier M h) m)) =
      ℓ (QuotientGroup.mk' N (m : A)) *
        line N M h hMN hc hp β c hβ (Subgroup.inclusion (le_carrier M h) m)
    rw [line_subgroup, hm, map_one, one_mul, hσβ]
  · change σ (line N M h hMN hc hp β c hβ (generator M h)) =
      ℓ (QuotientGroup.mk' N h) * line N M h hMN hc hp β c hβ (generator M h)
    rw [line_generator, hσc]

/-- Every value lies in any multiplicative subgroup containing the prescribed values.
In particular this supplies field-value bounds after taking the corresponding unit subgroup. -/
theorem line_range_le (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩)
    (L : Subgroup ℂˣ) (hβL : β.range ≤ L) (hcL : c ∈ L) :
    (line N M h hMN hc hp β c hβ).range ≤ L := by
  rintro y ⟨x, rfl⟩
  obtain ⟨m, i, he⟩ := exists_reduced N M h hMN hc hp x
  have heH : Subgroup.inclusion (le_carrier M h) m * generator M h ^ (i : ℕ) = x :=
    Subtype.ext he
  rw [← heH, map_mul, map_pow, line_subgroup, line_generator]
  exact L.mul_mem (hβL ⟨m, rfl⟩) (L.pow_mem hcL _)

end Feit.CyclicNormCarrier
