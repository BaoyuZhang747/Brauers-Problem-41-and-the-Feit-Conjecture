import Feit.NormalBaseMatchedInduction
import Feit.NormalBaseIntermediateConstituent
import Feit.NormalBaseMatchedIntermediateGeometry

/-!+# The component-pair step in the primitive reduction

The prescribed ordinary correspondent is admitted to the actual matched
bijection by its homogeneous restriction, with arbitrary multiplicity. The
normal-base construction then supplies a proper subgroup containing the
original supplement and an actual irreducible above its fixed induced
central character. The induced upper character is identified with the
prescribed one by its trace, rather than chosen independently.
-/

noncomputable section
namespace Feit.PrimitiveNormalBaseReturn

open Feit.NormalInductionCriterion Feit.MatchedCliffordBijection
open Feit.NormalBaseConjugation Feit.MatchedInducingCharacters

variable {G Ω : Type} [Group G] [Fintype G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

abbrev returnedSubgroup : Subgroup G := (MatchedPullbackData.lowerSubgroup P c).map V.subtype ⊔ Z

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "Uₐ" => Subgroup.map V.subtype (MatchedPullbackData.lowerSubgroup P c)
local notation "D" => returnedSubgroup V Z P c

omit [Fintype G] [Finite Ω] [V.Normal] [N.Normal] [N'.Normal] in
/-- The source multiplicity is positive because the prescribed ordinary
character has positive degree; it is not required to be one. -/
theorem multiplicity_pos (ξ : OrdinaryIrreducibleCharacter V) (v : ℕ)
    (h : ∀ n : N', ξ.character (n : V) = (v : ℂ) * theta.character (e n)) : 0 < v := by
  have hd : ξ.degree = v * theta.degree := by
    have h1 := h 1
    simp only [OneMemClass.coe_one, map_one, OrdinaryIrreducibleCharacter.character_one] at h1
    exact_mod_cast h1
  apply Nat.pos_of_ne_zero
  intro hv
  rw [hv, zero_mul] at hd
  exact ξ.degree_pos.ne' hd

/-- The actual upper trace lies above the transported normal character. -/
def upperCharacter (ξ : OrdinaryIrreducibleCharacter V) (v : ℕ)
    (h : ∀ n : N', ξ.character (n : V) = (v : ℂ) * theta.character (e n)) :
    UpperCharacters (theta := theta) e := by
  let : Fintype N' := Fintype.ofFinite N'
  exact ⟨Irr.ofOrdinary ξ, NormalBaseIntermediate.liesAbove_homogeneous N'.subtype
    (theta.pullbackOfEquiv e) ξ v (multiplicity_pos V e ξ v h) h⟩

omit [Finite Ω] [V.Normal] [N.Normal] [N'.Normal] in
@[simp] theorem upperCharacter_trace (ξ : OrdinaryIrreducibleCharacter V) (v : ℕ)
    (h : ∀ n : N', ξ.character (n : V) = (v : ℂ) * theta.character (e n)) :
    (upperCharacter V e ξ v h).val.realization.character = ξ.character :=
  Irr.realization_character _

include e hc in
/-- The resulting product subgroup has the exact original matched index. -/
theorem returned_index
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) (hcover : V ⊔ Z = ⊤) :
    (D).index = (N ⊓ H).relIndex N := by
  have htop : (⊤ : Subgroup V).map V.subtype = V := by
    ext x
    constructor
    · rintro ⟨v, _, rfl⟩
      exact v.property
    · intro hx
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  have hh := NormalBaseMatchedIntermediate.product_index V Z P e c hc ⊤
    (show V ⊓ Z ≤ (⊤ : Subgroup V).map V.subtype by rw [htop]; exact inf_le_left)
    hZ (show N' ≤ ⊤ from le_top)
  simpa only [top_inf_eq, htop, hcover, Subgroup.relIndex_top_right] using hh

include e hc in
theorem returned_proper
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) (hcover : V ⊔ Z = ⊤) :
    D < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have hi := returned_index V Z P e c hc hZ hcover
  rw [he, Subgroup.index_top] at hi
  have hgt := MatchedPullbackData.intermediate_index_gt_one P e c hc ⊤ le_top
  rw [MatchedPullbackData.intermediate_index P e c hc ⊤ le_top, ← hi] at hgt
  exact (Nat.lt_irrefl 1) hgt

include hc in
/-- A prescribed upper character gives a lower ordinary irreducible above
the same fixed character on Z, with exact field compositum. -/
theorem exists_returned_of_upper
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) (hcover : V ⊔ Z = ⊤)
    (hBrauer : BrauerRealisationInput V) (χ : UpperCharacters (theta := theta) e)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hcentral : ∀ k : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left k ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.val.realization.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))),
      f ≠ 0)
    (hinertia : ∀ x : G, (∀ k : (V ⊓ Z : Subgroup G),
      ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V)
    (Ξ : OrdinaryIrreducibleCharacter G)
    (hΞ : Ξ.character = inducedCharacterFunction V χ.val.realization.character) :
    Z ≤ D ∧ D < ⊤ ∧ (D).index = (N ⊓ H).relIndex N ∧
      ∃ Ψ : OrdinaryIrreducibleCharacter D,
        Irr.LiesAbove (Subgroup.inclusion (show Z ≤ D from le_sup_right))
          (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia))
          (Irr.ofOrdinary Ψ) ∧ Ψ.field = P.alpha.field ⊔ Ξ.field := by
  obtain ⟨Ξ₁, Ψ, hΞ₁, hΨ, hfield⟩ := NormalBaseMatchedInduction.exists_induced_pair
    V Z P e c hc hZ hcover hBrauer χ ν hcentral hAbove hinertia
  have hfields : Ξ₁.field = Ξ.field :=
    OrdinaryIrreducibleCharacter.field_eq_of_character_eq (hΞ₁.trans hΞ.symm)
  refine ⟨le_sup_right, returned_proper V Z P e c hc hZ hcover,
    returned_index V Z P e c hc hZ hcover, Ψ, ?_, ?_⟩
  · let ξ := χ.val.realization
    let β := (characterEquiv P e c hc χ).val.realization
    have hn : ∀ u : U, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
        ξ.character (u : V) / ξ.character 1 = β.character u / β.character 1 := by
      simpa only [ξ, β, Irr.realization_character] using
        (MatchedCompositum.characterEquiv_properties P e c hc hBrauer χ).2
    have hnA := NormalBaseMatchedInduction.normalized_ambient V P e c hc ξ β hn
    have hβ := NormalBase.lower_constituent_of_normalized_restriction V Uₐ Z
      (N'.map V.subtype) (centralizer_inf_le_ambientLower V P e c hc) hZ
      ξ (ambientLowerCharacter V P c β) ν hcentral hAbove hnA
    exact NormalBaseIntermediate.induced_liesAbove_original V Z Uₐ
      (ambientLower_le V P c) (intersection_le_ambientLower V Z P e c hc hZ)
      ν hinertia (ambientLowerCharacter V P c β) hcentral hβ Ψ hΨ
  · exact hfield.trans (congrArg (fun F => P.alpha.field ⊔ F) hfields)

include hc in
/-- The primitive reduction's component-pair application, without any
restriction on the homogeneous multiplicity. The actual lower constituent,
ordinary induction, properness, and field inclusion are all derived. -/
theorem exists_returned
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) (hcover : V ⊔ Z = ⊤)
    (hBrauer : BrauerRealisationInput V)
    (ξ : OrdinaryIrreducibleCharacter V) (v : ℕ)
    (homogeneous : ∀ n : N', ξ.character (n : V) = (v : ℂ) * theta.character (e n))
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hcentral : ∀ k : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left k ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : G, (∀ k : (V ⊓ Z : Subgroup G),
      ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V)
    (Ξ : OrdinaryIrreducibleCharacter G)
    (hΞ : Ξ.character = inducedCharacterFunction V ξ.character) :
    0 < v ∧ Z ≤ D ∧ D < ⊤ ∧ (D).index = (N ⊓ H).relIndex N ∧
      ∃ Ψ : OrdinaryIrreducibleCharacter D,
        Irr.LiesAbove (Subgroup.inclusion (show Z ≤ D from le_sup_right))
          (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia))
          (Irr.ofOrdinary Ψ) ∧ Ψ.field = P.alpha.field ⊔ Ξ.field ∧ Ξ.field ≤ Ψ.field := by
  let χ := upperCharacter V e ξ v homogeneous
  have ht : χ.val.realization.character = ξ.character := upperCharacter_trace V e ξ v homogeneous
  have ha : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.val.realization.representation.comp
        (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0 := by
    apply (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
      (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left)) (Irr.ofOrdinary ν)
      (Irr.ofOrdinary ξ) ν.representation χ.val.realization.representation rfl ht).mp
    exact (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
      (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left)) (Irr.ofOrdinary ν)
      (Irr.ofOrdinary ξ) ν.representation ξ.representation rfl rfl).mpr hAbove
  obtain ⟨hZD, hD, hi, Ψ, haΨ, hf⟩ := exists_returned_of_upper V Z P e c hc hZ hcover
    hBrauer χ ν hcentral ha hinertia Ξ (by rw [ht]; exact hΞ)
  refine ⟨multiplicity_pos V e ξ v homogeneous, hZD, hD, hi, Ψ, haΨ, hf, ?_⟩
  rw [hf]
  exact le_sup_right

include hc in
/-- The source's literal induction formula identifies the fixed character
on Z; it is not replaced by an existentially chosen constituent. -/
theorem exists_returned_for_eta
    (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) (hcover : V ⊔ Z = ⊤)
    (hBrauer : BrauerRealisationInput V)
    (ξ : OrdinaryIrreducibleCharacter V) (v : ℕ)
    (homogeneous : ∀ n : N', ξ.character (n : V) = (v : ℂ) * theta.character (e n))
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hcentral : ∀ k : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left k ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : G, (∀ k : (V ⊓ Z : Subgroup G),
      ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V)
    (Ξ : OrdinaryIrreducibleCharacter G)
    (hΞ : Ξ.character = inducedCharacterFunction V ξ.character)
    (η : OrdinaryIrreducibleCharacter Z)
    (hη : η.character = inducedCharacterFunction (V.subgroupOf Z)
      (fun k => ν.character (MackeyConsequences.intersectionEquiv V Z k))) :
    0 < v ∧ Z ≤ D ∧ D < ⊤ ∧ (D).index = (N ⊓ H).relIndex N ∧
      ∃ Ψ : OrdinaryIrreducibleCharacter D,
        Irr.LiesAbove (Subgroup.inclusion (show Z ≤ D from le_sup_right))
          (Irr.ofOrdinary η) (Irr.ofOrdinary Ψ) ∧
        Ψ.field = P.alpha.field ⊔ Ξ.field ∧ Ξ.field ≤ Ψ.field := by
  have he : Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia) =
      Irr.ofOrdinary η := by
    apply Irr.ext
    intro z
    change (MackeyConsequences.intersectionInduced V Z ν hinertia).character z = η.character z
    rw [MackeyConsequences.intersectionInduced_character, hη]
  simpa only [he] using exists_returned V Z P e c hc hZ hcover hBrauer ξ v homogeneous
    ν hcentral hAbove hinertia Ξ hΞ

end Feit.PrimitiveNormalBaseReturn
