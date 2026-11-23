import Feit.NormalBaseIntermediateConstituent

/-!
# Actual intermediate inductions from the original central constituent

The original inertia data construct the upper induction in JZ. Normalized
matched values force the same central constituent on the lower subgroup,
so its induction is irreducible without a second constituent premise.
-/

noncomputable section
namespace Feit.NormalBaseIntermediate

open Feit.NormalBase Feit.NormalInductionCriterion
open scoped BigOperators Classical

variable {G : Type*} [Group G] (V Z J : Subgroup G)
  (hJV : J ≤ V) (hCJ : V ⊓ Z ≤ J)

include hJV in
theorem original_centrality
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V) :
    ∀ x : (V ⊓ Z : Subgroup G), Subgroup.inclusion hCJ x ∈ Subgroup.center J := by
  intro x
  apply Subgroup.mem_center_iff.mpr
  intro j
  apply Subtype.ext
  exact congrArg (fun v : V => (v : G))
    (Subgroup.mem_center_iff.mp (hcentral x) ⟨(j : G), hJV j.property⟩)

variable [Fintype G]

include hJV in
/-- The lower constituent is forced by normalized central values; the
conclusion is a genuine nonzero intertwining map. -/
theorem lower_above (L : Subgroup G) (hCL : V ⊓ Z ≤ L)
    (ξ : OrdinaryIrreducibleCharacter J) (β : OrdinaryIrreducibleCharacter L)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCJ)), f ≠ 0)
    (hnormalized : ∀ x : (V ⊓ Z : Subgroup G),
      ξ.character (Subgroup.inclusion hCJ x) / (ξ.degree : ℂ) =
        β.character (Subgroup.inclusion hCL x) / (β.degree : ℂ)) :
    ∃ f : Representation.IntertwiningMap ν.representation
      (β.representation.comp (Subgroup.inclusion hCL)), f ≠ 0 := by
  have hscalar : ∀ x : (V ⊓ Z : Subgroup G),
      β.character (Subgroup.inclusion hCL x) = (β.degree : ℂ) * ν.character x := by
    intro x
    have hξ := character_restriction_eq_degree_mul_of_central_above J (V ⊓ Z)
      hCJ (original_centrality V Z J hJV hCJ hcentral) ξ ν hAbove x
    have hn := hnormalized x
    have hx : (ξ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.degree_pos.ne'
    have hb : (β.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr β.degree_pos.ne'
    have hn' : β.character (Subgroup.inclusion hCL x) / (β.degree : ℂ) = ν.character x := by
      rw [← hn, hξ]
      field_simp
    simpa only [mul_comm] using (div_eq_iff hb).mp hn'
  apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner ν.representation
    (β.representation.comp (Subgroup.inclusion hCL))).mp
  change characterInnerProduct ν.character (fun x => β.character (Subgroup.inclusion hCL x)) ≠ 0
  simp_rw [hscalar]
  have hself : characterInnerProduct ν.character ν.character = 1 := by
    simpa using inner_irreducible (V ⊓ Z) ν ν
  have hscale : characterInnerProduct ν.character (fun x => (β.degree : ℂ) * ν.character x) =
      (β.degree : ℂ) * characterInnerProduct ν.character ν.character := by
    unfold characterInnerProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hscale, hself, mul_one]
  exact Nat.cast_ne_zero.mpr β.degree_pos.ne'

variable [V.Normal] [Z.Normal]
  (ξ : OrdinaryIrreducibleCharacter J)
  (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
  (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
    Subgroup.inclusion inf_le_left x ∈ Subgroup.center V)
  (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
    (ξ.representation.comp (Subgroup.inclusion hCJ)), f ≠ 0)
  (hinertia : ∀ x : G,
    (∀ k : (V ⊓ Z : Subgroup G),
      ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V)

/-- The actual irreducible induction on JZ, constructed from the original
central constituent and original inertia subgroup. -/
def inducedFromOriginal : OrdinaryIrreducibleCharacter (ambient Z J) := by
  letI : (upper Z J).Normal := upper_normal V Z J hJV hCJ
  exact ordinaryInducedOfCentralAbove (upper Z J) (upper Z J ⊓ supplement Z J)
    inf_le_left (centrality V Z J hJV hcentral) (upperCharacter Z J ξ)
    (constituent V Z J hJV hCJ ν) (above V Z J hJV hCJ ξ ν hAbove)
    (inertia V Z J hJV hCJ ν hinertia)

theorem inducedFromOriginal_character :
    (inducedFromOriginal V Z J hJV hCJ ξ ν hcentral hAbove hinertia).character =
      inducedCharacterFunction (upper Z J) (upperCharacter Z J ξ).character := by
  let : (upper Z J).Normal := upper_normal V Z J hJV hCJ
  exact ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _

theorem inducedFromOriginal_liesAbove :
    Irr.LiesAbove (supplementEmbedding Z J)
      (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia))
      (Irr.ofOrdinary (inducedFromOriginal V Z J hJV hCJ ξ ν hcentral hAbove hinertia)) :=
  induced_liesAbove_original V Z J hJV hCJ ν hinertia ξ hcentral hAbove _
    (inducedFromOriginal_character V Z J hJV hCJ ξ ν hcentral hAbove hinertia)

end Feit.NormalBaseIntermediate
