import Feit.E7IsolatedPartitionCensusR36
import Feit.CyclicRestrictionPacketsR5
import Feit.ExtensionReturnHom
import Feit.CharacterTransport
import Feit.CharacterHom
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The actual A1D6 labels and the index-two restriction/inflation deduction
for part (i) of lit:e7-odd-connected-involution. The published interfaces are
full rational Jordan-label bijections, central twisting of series, and only
constituent inclusion for the original isotypy. Neither a series cardinality,
restriction irreducibility nor central triviality is supplied as a premise.
The original root/nonconjugacy proof supplies the disjoint series; it is not
promoted to a cited axiom here. All maps use the same S, pi and series. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators Classical
namespace Feit.E7OddConnectedInvolutionSeriesR39
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
  FiniteHomogeneousSymmetricR3 E7IsolatedPartitionCensusR36

private theorem partition_zero_card : Fintype.card (PartitionOf 0) = 1 := by
  rw [Fintype.card_congr (partitionEquiv 0).symm]
  change Fintype.card {v : Fin 0 → Fin 1 // Antitone v ∧ ∑ i, (v i).val = 0} = 1
  have hp (v : Fin 0 → Fin 1) : Antitone v ∧ ∑ i, (v i).val = 0 := by
    constructor
    · intro i; exact Fin.elim0 i
    · simp
  simp [hp]

private theorem partition_1_card : Fintype.card (PartitionOf 1) = 1 := by
  classical
  let rows : Finset (Fin 1 → Fin 2) :=
    {![1]}
  have hrows (v : Fin 1 → Fin 2) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 1 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl
      decide
    · rintro ⟨hm, hs⟩
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
      change (v 0).val = 1 at hs
      have hv : v = ![1] := by
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 1; omega
      simp [rows, hv]
  calc
    Fintype.card (PartitionOf 1) = Fintype.card (Shapes 1 1) :=
      Fintype.card_congr (partitionEquiv 1).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 1 := by decide

private theorem partition_2_card : Fintype.card (PartitionOf 2) = 2 := by
  classical
  let rows : Finset (Fin 2 → Fin 3) :=
    {![2, 0], ![1, 1]}
  have hrows (v : Fin 2 → Fin 3) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 2 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> decide
    · rintro ⟨hm, hs⟩
      have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 2) ≤ 1)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
      change (v 0).val + ((v 1).val) = 2 at hs
      by_cases hc0_2 : (v 0).val = 2
      ·
        have hv : v = ![2, 0] := by
          funext i
          fin_cases i <;> apply Fin.ext
          · change (v 0).val = 2; omega
          · change (v 1).val = 0; omega
        simp [rows, hv]
      ·
        have hv : v = ![1, 1] := by
          funext i
          fin_cases i <;> apply Fin.ext
          · change (v 0).val = 1; omega
          · change (v 1).val = 1; omega
        simp [rows, hv]
  calc
    Fintype.card (PartitionOf 2) = Fintype.card (Shapes 2 2) :=
      Fintype.card_congr (partitionEquiv 2).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 2 := by decide

private theorem partition_4_card : Fintype.card (PartitionOf 4) = 5 := by
  classical
  let rows : Finset (Fin 4 → Fin 5) :=
    {![4, 0, 0, 0], ![3, 1, 0, 0], ![2, 2, 0, 0], ![2, 1, 1, 0], ![1, 1, 1, 1]}
  have hrows (v : Fin 4 → Fin 5) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 4 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨hm, hs⟩
      have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 4) ≤ 1)
      have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 4) ≤ 2)
      have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 4) ≤ 3)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
      change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val))) = 4 at hs
      by_cases hc0_4 : (v 0).val = 4
      ·
        have hv : v = ![4, 0, 0, 0] := by
          funext i
          fin_cases i <;> apply Fin.ext
          · change (v 0).val = 4; omega
          · change (v 1).val = 0; omega
          · change (v 2).val = 0; omega
          · change (v 3).val = 0; omega
        simp [rows, hv]
      ·
        by_cases hc0_3 : (v 0).val = 3
        ·
          have hv : v = ![3, 1, 0, 0] := by
            funext i
            fin_cases i <;> apply Fin.ext
            · change (v 0).val = 3; omega
            · change (v 1).val = 1; omega
            · change (v 2).val = 0; omega
            · change (v 3).val = 0; omega
          simp [rows, hv]
        ·
          by_cases hc0_2 : (v 0).val = 2
          ·
            by_cases hc1_2 : (v 1).val = 2
            ·
              have hv : v = ![2, 2, 0, 0] := by
                funext i
                fin_cases i <;> apply Fin.ext
                · change (v 0).val = 2; omega
                · change (v 1).val = 2; omega
                · change (v 2).val = 0; omega
                · change (v 3).val = 0; omega
              simp [rows, hv]
            ·
              have hv : v = ![2, 1, 1, 0] := by
                funext i
                fin_cases i <;> apply Fin.ext
                · change (v 0).val = 2; omega
                · change (v 1).val = 1; omega
                · change (v 2).val = 1; omega
                · change (v 3).val = 0; omega
              simp [rows, hv]
          ·
            have hv : v = ![1, 1, 1, 1] := by
              funext i
              fin_cases i <;> apply Fin.ext
              · change (v 0).val = 1; omega
              · change (v 1).val = 1; omega
              · change (v 2).val = 1; omega
              · change (v 3).val = 1; omega
            simp [rows, hv]
  calc
    Fintype.card (PartitionOf 4) = Fintype.card (Shapes 4 4) :=
      Fintype.card_congr (partitionEquiv 4).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 5 := by decide

private theorem partition_5_card : Fintype.card (PartitionOf 5) = 7 := by
  classical
  let rows : Finset (Fin 5 → Fin 6) :=
    {![5, 0, 0, 0, 0], ![4, 1, 0, 0, 0], ![3, 2, 0, 0, 0], ![3, 1, 1, 0, 0], ![2, 2, 1, 0, 0], ![2, 1, 1, 1, 0], ![1, 1, 1, 1, 1]}
  have hrows (v : Fin 5 → Fin 6) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 5 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨hm, hs⟩
      have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 5) ≤ 1)
      have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 5) ≤ 2)
      have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 5) ≤ 3)
      have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 5) ≤ 4)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
      change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val)))) = 5 at hs
      by_cases hc0_5 : (v 0).val = 5
      ·
        have hv : v = ![5, 0, 0, 0, 0] := by
          funext i
          fin_cases i <;> apply Fin.ext
          · change (v 0).val = 5; omega
          · change (v 1).val = 0; omega
          · change (v 2).val = 0; omega
          · change (v 3).val = 0; omega
          · change (v 4).val = 0; omega
        simp [rows, hv]
      ·
        by_cases hc0_4 : (v 0).val = 4
        ·
          have hv : v = ![4, 1, 0, 0, 0] := by
            funext i
            fin_cases i <;> apply Fin.ext
            · change (v 0).val = 4; omega
            · change (v 1).val = 1; omega
            · change (v 2).val = 0; omega
            · change (v 3).val = 0; omega
            · change (v 4).val = 0; omega
          simp [rows, hv]
        ·
          by_cases hc0_3 : (v 0).val = 3
          ·
            by_cases hc1_2 : (v 1).val = 2
            ·
              have hv : v = ![3, 2, 0, 0, 0] := by
                funext i
                fin_cases i <;> apply Fin.ext
                · change (v 0).val = 3; omega
                · change (v 1).val = 2; omega
                · change (v 2).val = 0; omega
                · change (v 3).val = 0; omega
                · change (v 4).val = 0; omega
              simp [rows, hv]
            ·
              have hv : v = ![3, 1, 1, 0, 0] := by
                funext i
                fin_cases i <;> apply Fin.ext
                · change (v 0).val = 3; omega
                · change (v 1).val = 1; omega
                · change (v 2).val = 1; omega
                · change (v 3).val = 0; omega
                · change (v 4).val = 0; omega
              simp [rows, hv]
          ·
            by_cases hc0_2 : (v 0).val = 2
            ·
              by_cases hc1_2 : (v 1).val = 2
              ·
                have hv : v = ![2, 2, 1, 0, 0] := by
                  funext i
                  fin_cases i <;> apply Fin.ext
                  · change (v 0).val = 2; omega
                  · change (v 1).val = 2; omega
                  · change (v 2).val = 1; omega
                  · change (v 3).val = 0; omega
                  · change (v 4).val = 0; omega
                simp [rows, hv]
              ·
                have hv : v = ![2, 1, 1, 1, 0] := by
                  funext i
                  fin_cases i <;> apply Fin.ext
                  · change (v 0).val = 2; omega
                  · change (v 1).val = 1; omega
                  · change (v 2).val = 1; omega
                  · change (v 3).val = 1; omega
                  · change (v 4).val = 0; omega
                simp [rows, hv]
            ·
              have hv : v = ![1, 1, 1, 1, 1] := by
                funext i
                fin_cases i <;> apply Fin.ext
                · change (v 0).val = 1; omega
                · change (v 1).val = 1; omega
                · change (v 2).val = 1; omega
                · change (v 3).val = 1; omega
                · change (v 4).val = 1; omega
              simp [rows, hv]
  calc
    Fintype.card (PartitionOf 5) = Fintype.card (Shapes 5 5) :=
      Fintype.card_congr (partitionEquiv 5).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 7 := by decide

/-- Unequal middle-weight unordered pairs are actual two-element subsets. -/
abbrev MiddlePairs := {s : Finset (PartitionOf 3) // s.card = 2}

/-- Smaller-weight representatives, unequal middle pairs, and signed equal pairs. -/
abbrev D6PrincipalLabels :=
  (PartitionOf 0 × PartitionOf 6) ⊕
    (PartitionOf 1 × PartitionOf 5) ⊕
      (PartitionOf 2 × PartitionOf 4) ⊕
        MiddlePairs ⊕ (PartitionOf 3 × Fin 2)

/-- Ordered B2 bipartitions, including both orientations of unequal weights. -/
abbrev B2Labels := (PartitionOf 0 × PartitionOf 2) ⊕
  (PartitionOf 1 × PartitionOf 1) ⊕ (PartitionOf 2 × PartitionOf 0)

/-- The full A1D6 unipotent labels, without a finite rational-point product claim. -/
abbrev SeriesLabels := Fin 2 × (D6PrincipalLabels ⊕ B2Labels)

private theorem weight_normalization (a b : ℕ) (h : a + b = 6) :
    (a < b ∧ (a = 0 ∨ a = 1 ∨ a = 2)) ∨
      (a = 3 ∧ b = 3) ∨ (b < a ∧ (b = 0 ∨ b = 1 ∨ b = 2)) := by
  omega

private theorem middle_card : Fintype.card MiddlePairs = 3 := by
  classical
  calc
    Fintype.card MiddlePairs =
        ((Finset.univ : Finset (PartitionOf 3)).powersetCard 2).card :=
      Fintype.card_of_subtype _ (by intro s; simp)
    _ = 3 := by rw [Finset.card_powersetCard, Finset.card_univ, partition_three_card]; decide

theorem principal_labels_card : Fintype.card D6PrincipalLabels = 37 := by
  classical
  simp only [D6PrincipalLabels, Fintype.card_sum, Fintype.card_prod,
    partition_zero_card, partition_1_card, partition_2_card, partition_three_card,
    partition_4_card, partition_5_card, partition_six_card, middle_card, Fintype.card_fin]

theorem b2_labels_card : Fintype.card B2Labels = 5 := by
  simp only [B2Labels, Fintype.card_sum, Fintype.card_prod,
    partition_zero_card, partition_1_card, partition_2_card]

theorem series_labels_card : Nat.card SeriesLabels = 84 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin 2 × (D6PrincipalLabels ⊕ B2Labels)) = 84
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    principal_labels_card, b2_labels_card]

section OriginalSeries
variable {D N : Type} [Group D] [Group N] [Finite D] [Finite N]
  (S : Subgroup D) [S.Normal]

private theorem quotient_lines (hindex : Nat.card (D ⧸ S) = 2)
    (epsilon : D ⧸ S →* ℂˣ) (hne : epsilon ≠ 1) :
    ∀ ell : D ⧸ S →* ℂˣ, ell = 1 ∨ ell = epsilon := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : IsCyclic (D ⧸ S) := isCyclic_of_prime_card hindex
  have hc : Nat.card (D ⧸ S →* ℂˣ) = 2 :=
    (ExtensionReturnHom.lineGroup_card (E := D ⧸ S)).trans hindex
  obtain ⟨u, hu, huq⟩ := (Nat.card_eq_two_iff' (1 : D ⧸ S →* ℂˣ)).mp hc
  intro ell
  by_cases h : ell = 1
  · exact Or.inl h
  · exact Or.inr ((huq ell h).trans (huq epsilon hne).symm)

variable (ED EZ : Set (Irr D)) (epsilon : D ⧸ S →* ℂˣ)
  (hindex : Nat.card (D ⧸ S) = 2) (hne : epsilon ≠ 1)
  (hdisjoint : Disjoint ED EZ)
  (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)

include hdisjoint htwist in
private theorem epsilon_not_self {chi : Irr D} (hc : chi ∈ ED) :
    chi.twist (epsilon.comp (QuotientGroup.mk' S)) ≠ chi := by
  intro he
  have hz := htwist chi hc
  rw [he] at hz
  exact Set.disjoint_left.mp hdisjoint hc hz

include hindex hne hdisjoint htwist in
/-- The singleton packet is derived; its nonzero coefficient is exactly one. -/
theorem actual_restriction {chi : Irr D} (hc : chi ∈ ED) :
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = (chi : D → ℂ) ∘ S.subtype := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : IsCyclic (D ⧸ S) := isCyclic_of_prime_card hindex
  have hself : Nat.card {ell : D ⧸ S →* ℂˣ //
      chi.twist (ell.comp (QuotientGroup.mk' S)) = chi} = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨1, by simp⟩, ?_⟩
    rintro ⟨ell, he⟩
    apply Subtype.ext
    rcases quotient_lines S hindex epsilon hne ell with h | h
    · exact h
    · subst ell
      exact False.elim (epsilon_not_self S ED EZ epsilon hdisjoint htwist hc he)
  have hcard : Nat.card {theta : Irr S // Irr.LiesAbove S.subtype theta chi} = 1 :=
    (CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card S chi).trans hself
  obtain ⟨theta, htheta⟩ := CyclicRestrictionCountsR4.exists_constituent S.subtype chi
  have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
  have huniq (tau : Irr S) (ht : Irr.LiesAbove S.subtype tau chi) : tau = theta :=
    congrArg Subtype.val (hsub.elim ⟨tau, ht⟩ ⟨theta, htheta⟩)
  let R := chi.realization.representation.comp S.subtype
  have hR : Representation.character R = (chi : D → ℂ) ∘ S.subtype := by
    change chi.realization.character ∘ S.subtype = _
    rw [Irr.realization_character]
  have hv : OrdinaryVirtualExpansionR2.character R = Finsupp.single theta 1 := by
    apply Finsupp.ext
    intro tau
    have he := OrdinaryVirtualExpansionR2.coefficient_pairing R tau
    rw [hR] at he
    by_cases ht : tau = theta
    · subst tau
      rw [CyclicOrdinaryRestrictionR3.pairing_eq_one S chi theta htheta] at he
      have hz : (OrdinaryVirtualExpansionR2.character R) theta = 1 := by exact_mod_cast he
      simpa using hz
    · have hn : ¬ Irr.LiesAbove S.subtype tau chi := fun ha => ht (huniq tau ha)
      rw [not_ne_iff.mp hn] at he
      have hz : (OrdinaryVirtualExpansionR2.character R) tau = 0 := by exact_mod_cast he
      simpa [ht] using hz
  have hchar : theta.realization.character = Representation.character R := by
    calc
      theta.realization.character = (theta : S → ℂ) := theta.realization_character
      _ = VirtualCharacter.character (Finsupp.single theta 1) := by simp
      _ = Representation.character R := by rw [← hv, OrdinaryVirtualExpansionR2.character_values]
  letI : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    theta.realization.representation R hchar
  let f := Representation.IntertwiningMap.equivLinearMapAsModule
    theta.realization.representation R e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  have hirr : Representation.IsIrreducible R := by
    apply (Representation.irreducible_iff_isSimpleModule_asModule R).mpr
    exact IsSimpleModule.congr (LinearEquiv.ofBijective f hf).symm
  exact ⟨⟨chi.realization.dimension, R, hirr⟩, hR⟩

include hindex hne hdisjoint htwist in
/-- The two quotient lines and disjoint original series force distinct restrictions. -/
theorem restriction_injective {chi psi : Irr D} (hc : chi ∈ ED) (hp : psi ∈ ED)
    (he : (chi : D → ℂ) ∘ S.subtype = (psi : D → ℂ) ∘ S.subtype) : chi = psi := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : IsCyclic (D ⧸ S) := isCyclic_of_prime_card hindex
  obtain ⟨ell, hell⟩ := CyclicRestrictionPacketsR5.exists_quotient_twist_of_restriction_eq S chi psi he
  rcases quotient_lines S hindex epsilon hne ell with h | h
  · subst ell
    simpa using hell.symm
  · subst ell
    have hz := htwist chi hc
    rw [← hell] at hz
    exact False.elim (Set.disjoint_left.mp hdisjoint hp hz)

/-- The central translate gives the same restrictions, so the two series are not added. -/
theorem translated_restriction (chi : Irr D) :
    ((chi.twist (epsilon.comp (QuotientGroup.mk' S)) : D → ℂ) ∘ S.subtype) =
      (chi : D → ℂ) ∘ S.subtype :=
  CharacterTwistRestrictionR3.irr_character_comp (QuotientGroup.mk' S) S.subtype
    (fun s => (QuotientGroup.eq_one_iff _).mpr s.property) epsilon chi

private theorem self_pairing_ne_zero (theta : Irr N) :
    characterInnerProduct (theta : N → ℂ) (theta : N → ℂ) ≠ 0 := by
  letI : Representation.IsIrreducible theta.realization.representation := theta.realization.irreducible
  rw [← theta.realization_character]
  change characterInnerProduct (Representation.character theta.realization.representation)
    (Representation.character theta.realization.representation) ≠ 0
  rw [characterInnerProduct_eq_finrank,
    Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  exact one_ne_zero

include hindex hne hdisjoint htwist in
/-- Part (i) for the original fixed-point isotypy: 84, actual inflation, and Z-triviality.
The two full Jordan-label maps are the cited inputs. Disjointness is supplied
by the separate original root/nonconjugacy deduction; SFTV is constituent-only. -/
theorem original_series (pi : N →* S) (hpi : Function.Surjective pi)
    (Z : Subgroup N) (hker : pi.ker = Z) (EN : Set (Irr N))
    (labelsD : SeriesLabels ≃ ED) (labelsN : SeriesLabels ≃ EN)
    (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr N,
      Irr.LiesAbove (S.subtype.comp pi) theta chi → theta ∈ EN) :
    Nat.card EN = 84 ∧
      ∃ lift : ED → EN, Function.Bijective lift ∧
        (∀ chi : ED, ∃ rho : OrdinaryIrreducibleCharacter S,
          rho.character = (chi.val : D → ℂ) ∘ S.subtype ∧
          (lift chi).val = Irr.ofOrdinary (rho.pullback pi hpi)) ∧
        ∀ theta : EN, ∀ z : N, z ∈ Z → theta.val z = theta.val 1 := by
  classical
  have hd : Nat.card ED = 84 := (Nat.card_congr labelsD).symm.trans series_labels_card
  have hn : Nat.card EN = 84 := (Nat.card_congr labelsN).symm.trans series_labels_card
  letI : Finite ED := Nat.finite_of_card_ne_zero (by rw [hd]; decide)
  letI : Finite EN := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  letI : Fintype ED := Fintype.ofFinite ED
  letI : Fintype EN := Fintype.ofFinite EN
  have hex (chi : ED) := actual_restriction S ED EZ epsilon hindex hne hdisjoint htwist chi.property
  let rho (chi : ED) : OrdinaryIrreducibleCharacter S := (hex chi).choose
  have hrho (chi : ED) : (rho chi).character = (chi.val : D → ℂ) ∘ S.subtype :=
    (hex chi).choose_spec
  let inflated (chi : ED) : Irr N := Irr.ofOrdinary ((rho chi).pullback pi hpi)
  have hvalue (chi : ED) : (inflated chi : N → ℂ) =
      (chi.val : D → ℂ) ∘ (S.subtype.comp pi) := by
    funext n
    change (rho chi).character (pi n) = chi.val (S.subtype (pi n))
    exact congrFun (hrho chi) (pi n)
  have hmember (chi : ED) : inflated chi ∈ EN := by
    apply hSFTV chi.val chi.property (inflated chi)
    unfold Irr.LiesAbove
    rw [← hvalue chi]
    exact self_pairing_ne_zero (inflated chi)
  let lift (chi : ED) : EN := ⟨inflated chi, hmember chi⟩
  have hinj : Function.Injective lift := by
    intro chi psi he
    apply Subtype.ext
    apply restriction_injective S ED EZ epsilon hindex hne hdisjoint htwist chi.property psi.property
    funext s
    obtain ⟨n, hnpi⟩ := hpi s
    have hv := congrArg (fun theta : EN => theta.val n) he
    change inflated chi n = inflated psi n at hv
    rw [congrFun (hvalue chi) n, congrFun (hvalue psi) n] at hv
    simpa only [Function.comp_apply, MonoidHom.comp_apply, hnpi] using hv
  have hbij : Function.Bijective lift :=
    (Fintype.bijective_iff_injective_and_card lift).mpr
      ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hd.trans hn.symm⟩
  refine ⟨hn, lift, hbij, ?_, ?_⟩
  · intro chi
    exact ⟨rho chi, hrho chi, rfl⟩
  · intro theta z hz
    obtain ⟨chi, rfl⟩ := hbij.surjective theta
    have hpiz : pi z = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact hz)
    change inflated chi z = inflated chi 1
    rw [congrFun (hvalue chi) z, congrFun (hvalue chi) 1]
    simp only [Function.comp_apply, MonoidHom.comp_apply, hpiz, map_one]

end OriginalSeries
end Feit.E7OddConnectedInvolutionSeriesR39
