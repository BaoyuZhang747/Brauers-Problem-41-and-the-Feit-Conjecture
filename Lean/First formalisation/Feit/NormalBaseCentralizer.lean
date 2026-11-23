import Feit.NormalizedMackeyRestriction
import Feit.NormalBaseInduction

/-!
# The actual common-centralizer comparison in normal-base induction

The common group here is literally `C_A(N)`. Its containment in `UZ`, the
two product covers, equal preimages, and subgroup indices follow from the
normal-base geometry. The proved Mackey restriction transfers normalized
inducing values to normalized induced values. The final endpoint uses the
actual induced irreducibles constructed from central constituent and inertia
data, so there is no assumed Mackey formula or induced realization.
-/

noncomputable section

namespace Feit.NormalBase

open NormalInductionCriterion NormalizedMackeyRestriction

variable {A : Type*} [Group A] (V U Z N : Subgroup A) [V.Normal] [Z.Normal]
  (hUV : U ≤ V) (hD : V ⊓ Subgroup.centralizer (N : Set A) ≤ U)
  (hA : V ⊔ Z = ⊤) (hZ : Z ≤ Subgroup.centralizer (N : Set A))

include hD hA hZ in
omit [V.Normal] in
/-- The common centralizer is actually contained in the lower product. -/
theorem centralizer_le_lower_product : Subgroup.centralizer (N : Set A) ≤ U ⊔ Z := by
  rw [centralizer_eq_product V Z N hA hZ]
  exact sup_le_sup_right hD Z

/-- The literal inclusion of the common centralizer into the lower ambient group. -/
def centralizerIntoProduct : Subgroup.centralizer (N : Set A) →* (U ⊔ Z : Subgroup A) :=
  Subgroup.inclusion (centralizer_le_lower_product V U Z N hD hA hZ)

include hA hZ in
omit [V.Normal] in
/-- The upper ambient group is covered by its normal subgroup and the
actual common centralizer. -/
theorem centralizer_upper_cover : ∀ a : A, ∃ v : V, ∃ t : Subgroup.centralizer (N : Set A),
    a = (v : A) * ((Subgroup.centralizer (N : Set A)).subtype t) := by
  intro a
  have ha : a ∈ V ⊔ Z := by rw [hA]; trivial
  obtain ⟨v, hv, z, hz, hvz⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  exact ⟨⟨v, hv⟩, ⟨z, hZ hz⟩, hvz.symm⟩

omit [V.Normal] in
/-- The lower product has the corresponding literal product cover. -/
theorem centralizer_lower_cover : ∀ a : (U ⊔ Z : Subgroup A),
    ∃ u : U.subgroupOf (U ⊔ Z), ∃ t : Subgroup.centralizer (N : Set A),
      a = (u : (U ⊔ Z : Subgroup A)) * centralizerIntoProduct V U Z N hD hA hZ t := by
  intro a
  obtain ⟨u, hu, z, hz, huz⟩ := Subgroup.mem_sup_of_normal_right.mp a.property
  refine ⟨⟨⟨u, Subgroup.mem_sup_left hu⟩, hu⟩, ⟨z, hZ hz⟩, ?_⟩
  exact Subtype.ext huz.symm

include hUV in
omit [V.Normal] in
/-- Both preimages inside the literal centralizer are the same subgroup. -/
theorem centralizer_common_preimage :
    V.comap (Subgroup.centralizer (N : Set A)).subtype =
      (U.subgroupOf (U ⊔ Z)).comap (centralizerIntoProduct V U Z N hD hA hZ) := by
  ext t
  change (t : A) ∈ V ↔ (t : A) ∈ U
  exact ⟨fun ht => hD ⟨ht, t.property⟩, fun ht => hUV ht⟩

variable [Finite A]

include hUV in
/-- The normalized common-centralizer comparison for the literal induced
functions. Both restrictions and their degree indices have been proved. -/
theorem normalized_induction_on_centralizer
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ))
    (t : Subgroup.centralizer (N : Set A)) :
    inducedCharacterFunction V ξ.character (t : A) /
        inducedCharacterFunction V ξ.character 1 =
      inducedCharacterFunction (U.subgroupOf (U ⊔ Z))
          (characterInSubgroup U (U ⊔ Z) le_sup_left β).character
          (centralizerIntoProduct V U Z N hD hA hZ t) /
        inducedCharacterFunction (U.subgroupOf (U ⊔ Z))
          (characterInSubgroup U (U ⊔ Z) le_sup_left β).character 1 := by
  have hC : V ⊓ Z ≤ U := (inf_le_inf_left V hZ).trans hD
  let : (U.subgroupOf (U ⊔ Z)).Normal :=
    lower_subgroupOf_normal V U (U ⊔ Z) hUV (product_inf_eq U V Z hUV hC)
  apply normalized_restrictions_eq V (Subgroup.centralizer (N : Set A)).subtype
    (U.subgroupOf (U ⊔ Z)) (centralizerIntoProduct V U Z N hD hA hZ)
    (centralizer_upper_cover V Z N hA hZ)
    (centralizer_lower_cover V U Z N hD hA hZ)
    (centralizer_common_preimage V U Z N hUV hD hA hZ)
    ξ (characterInSubgroup U (U ⊔ Z) le_sup_left β) ?_ t
  intro x hxV hxU
  exact hnormalized ⟨(x : A), hxV, x.property⟩

variable [Fintype A]

/-- The final normalized comparison for actual irreducible induced
characters. The central constituents and their inertia construct both
representations; the restriction formula and degree ratios are derived. -/
theorem normalized_central_induced
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup A))
    (hcentral : ∀ c : (V ⊓ Z : Subgroup A),
      Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hAbove' : ∃ f : Representation.IntertwiningMap ν.representation
      (β.representation.comp (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD))), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : (V ⊓ Z : Subgroup A), ν.character (normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ))
    (t : Subgroup.centralizer (N : Set A)) :
    (ordinaryInducedOfCentralAbove V (V ⊓ Z) inf_le_left hcentral ξ ν hAbove hinertia).character
        (t : A) /
      ((ordinaryInducedOfCentralAbove V (V ⊓ Z) inf_le_left hcentral ξ ν hAbove hinertia).degree : ℂ) =
    (lowerProductInduced V U hUV Z ((inf_le_inf_left V hZ).trans hD)
        β ν hcentral hAbove' hinertia).character (centralizerIntoProduct V U Z N hD hA hZ t) /
      ((lowerProductInduced V U hUV Z ((inf_le_inf_left V hZ).trans hD)
        β ν hcentral hAbove' hinertia).degree : ℂ) := by
  let Ξ := ordinaryInducedOfCentralAbove V (V ⊓ Z) inf_le_left hcentral ξ ν hAbove hinertia
  let Ψ := lowerProductInduced V U hUV Z ((inf_le_inf_left V hZ).trans hD)
    β ν hcentral hAbove' hinertia
  change Ξ.character (t : A) / (Ξ.degree : ℂ) =
    Ψ.character (centralizerIntoProduct V U Z N hD hA hZ t) / (Ψ.degree : ℂ)
  rw [← Ξ.character_one, ← Ψ.character_one]
  have hu : Ξ.character = inducedCharacterFunction V ξ.character :=
    ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _
  have hl : Ψ.character = inducedCharacterFunction (U.subgroupOf (U ⊔ Z))
      (characterInSubgroup U (U ⊔ Z) le_sup_left β).character :=
    lowerProductInduced_character _ _ _ _ _ _ _ _ _ _
  rw [hu, hl]
  exact normalized_induction_on_centralizer V U Z N hUV hD hA hZ ξ β hnormalized t

end Feit.NormalBase
