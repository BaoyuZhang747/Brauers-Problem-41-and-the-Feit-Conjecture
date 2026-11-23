import Feit.MatchedPairs

/-!
# Restriction pieces for matched pairs

Source: corrected round-08 `parts/reduction.tex`, the paragraph following
`red:source-condition` (lines 277-282). Restricting the upper group to a subgroup
containing the normal group preserves the factorisation and proper lower
intersection. Containing the action kernel/centralizer also preserves it under
the inclusion into the original group.

The ordinary representations and their simultaneous complex coefficient-return
data are restricted along actual homomorphisms below. This does not construct
new matched pairs, prove the original character correspondence, or establish
the separate equivalence of the complex model with the manuscript's Qab model.
-/

namespace Feit

section Geometry

variable {Ω A : Type*} [Group Ω] [Group A]

/-- The lower intersection is unchanged as an actual subgroup of the ambient
group when the restricted upper subgroup contains `N`. -/
theorem matched_restriction_lower_intersection (N H E : Subgroup Ω)
    (hNE : N ≤ E) : N ⊓ (H ⊓ E) = N ⊓ H := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1⟩
  · intro hx
    exact ⟨hx.1, hx.2, hNE hx.1⟩

/-- Centralizing the unchanged normal group inside `E` is exactly membership
in the original centralizer restricted to `E`. -/
theorem matched_restriction_centralizer (N E : Subgroup Ω)
    (hNE : N ≤ E) :
    Subgroup.centralizer (N.subgroupOf E : Set E) =
      (Subgroup.centralizer (N : Set Ω)).subgroupOf E := by
  ext e
  constructor
  · intro he
    change (e : Ω) ∈ Subgroup.centralizer (N : Set Ω)
    intro n hn
    exact congrArg Subtype.val (he ⟨n, hNE hn⟩ hn)
  · intro he
    intro n hn
    apply Subtype.ext
    exact he (n : Ω) hn

/-- If `E` contains the original centralizer, its restricted centralizer maps
back to precisely that same subgroup, not just a smaller intersection. -/
theorem matched_restriction_centralizer_map (N E : Subgroup Ω)
    (hNE : N ≤ E) (hDE : Subgroup.centralizer (N : Set Ω) ≤ E) :
    (Subgroup.centralizer (N.subgroupOf E : Set E)).map E.subtype =
      Subgroup.centralizer (N : Set Ω) := by
  rw [matched_restriction_centralizer N E hNE]
  exact Subgroup.map_subgroupOf_eq_of_le hDE

/-- All four group-geometric requirements in `MatchedPairGeometry` restrict
to an intermediate upper subgroup containing the original normal group. -/
theorem MatchedPairGeometry.restrict {N H : Subgroup Ω}
    (P : MatchedPairGeometry N H) (E : Subgroup Ω) (hNE : N ≤ E) :
    MatchedPairGeometry (N.subgroupOf E) (H.subgroupOf E) := by
  refine ⟨P.normal.comap E.subtype, ?_, ?_, ?_⟩
  · rw [matched_restriction_centralizer N E hNE]
    intro e he
    exact P.centralizer_le he
  · intro e
    have hRange : N.subtype.range ≤ E := by
      simpa only [Subgroup.range_subtype] using hNE
    obtain ⟨n, h, hfactor⟩ :=
      matched_factor_intermediate N.subtype H E hRange P.factor e
    refine ⟨⟨⟨(n : Ω), hNE n.property⟩, n.property⟩,
      ⟨⟨(h : Ω), h.property.1⟩, h.property.2⟩, ?_⟩
    apply Subtype.ext
    exact hfactor
  · refine lt_of_le_of_ne inf_le_left ?_
    intro hEq
    have hNH : N ≤ H := by
      intro n hn
      have hnE : (⟨n, hNE hn⟩ : E) ∈ N.subgroupOf E := hn
      have hboth : (⟨n, hNE hn⟩ : E) ∈ N.subgroupOf E ⊓ H.subgroupOf E := by
        rw [hEq]
        exact hnE
      exact hboth.2
    exact (not_le_of_gt P.lower_proper) (le_inf le_rfl hNH)

/-- An action kernel already contained in the lower group remains contained
after restricting the upper action along the subgroup inclusion. -/
theorem matched_restriction_kernel_le (π : Ω →* A) (H E : Subgroup Ω)
    (hker : π.ker ≤ H) :
    (π.comp E.subtype).ker ≤ H.subgroupOf E := by
  intro e he
  exact hker he

/-- Containment of the original kernel in `E` gives its exact preservation
under the ambient inclusion. -/
theorem matched_restriction_kernel_map (π : Ω →* A) (E : Subgroup Ω)
    (hkerE : π.ker ≤ E) :
    ((π.comp E.subtype).ker).map E.subtype = π.ker := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    exact he
  · intro hx
    exact ⟨⟨x, hkerE hx⟩, hx, rfl⟩

end Geometry

noncomputable section

/-- The actual inclusion of the restricted lower group into the original lower
group. Its domain is the subgroup of `E` whose elements also belong to `H`. -/
def restrictedLowerInclusion {Ω : Type*} [Group Ω] (H E : Subgroup Ω) :
    H.subgroupOf E →* H where
  toFun h := ⟨((h : E) : Ω), h.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction preserves the common return data, with the SAME conjugating
matrices and the quotient character composed with the natural quotient map.
The restrictions are genuine ordinary representations obtained by composition.
The unchanged-normal-group hypothesis is needed by the separate geometry
theorem, but not by this representation restriction itself. -/
def ComplexCommonReturn.restrict
    {Ω : Type*} [Group Ω] {N H : Subgroup Ω} [N.Normal] {r s : ℕ}
    {R : Representation ℂ Ω (Fin r → ℂ)}
    {S : Representation ℂ H (Fin s → ℂ)} {σ : ℂ ≃ₐ[ℚ] ℂ}
    (P : ComplexCommonReturn N H R S σ) (E : Subgroup Ω) :
    ComplexCommonReturn (N.subgroupOf E) (H.subgroupOf E)
      (R.comp E.subtype) (S.comp (restrictedLowerInclusion H E)) σ where
  returnCharacter := P.returnCharacter.comp
    (QuotientGroup.map (N.subgroupOf E) N E.subtype le_rfl)
  upperConjugator := P.upperConjugator
  lowerConjugator := P.lowerConjugator
  upper_return e := P.upper_return (e : Ω)
  lower_return h := P.lower_return (restrictedLowerInclusion H E h)

end
end Feit
