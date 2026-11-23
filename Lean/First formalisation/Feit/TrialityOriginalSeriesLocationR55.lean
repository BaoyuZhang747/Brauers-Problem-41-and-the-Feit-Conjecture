import Feit.TrialitySixRowIsolationR32

/-! Locate the SAME prescribed character in the original rational-series
partition. The six-row geometry supplies actual centralizers and Levis;
the existing R32 deductions supply isolation, parity and the unique four-row
character index. No raw-case or matched-pair factory is an input or output. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalSeriesLocationR55
open TrialitySixRowIsolationR32

/-- The four nonisolated rows retain their individual original row tags. -/
def ProperRow (r : Row) : Prop :=
  r = .J2 ∨ r = .J3 ∨ r = .J4 ∨ r = .J5

/-- The actual rational-series partition selects a unique class for this chi. -/
theorem unique_series_class {C S : Type*} [Group S] [Finite S]
    (Series : C → Set (Irr S))
    (hcover : ∀ psi : Irr S, ∃ c : C, psi ∈ Series c)
    (hdisjoint : ∀ c d : C, ∀ psi : Irr S,
      psi ∈ Series c → psi ∈ Series d → c = d)
    (chi : Irr S) : ∃! c : C, chi ∈ Series c := by
  obtain ⟨c, hc⟩ := hcover chi
  exact ⟨c, hc, fun d hd => hdisjoint d c chi hd hc⟩

/-- Only the classification choice is derived. The branch HC/cohomology data
remain separate original application obligations on the selected class. -/
theorem original_location {C G S K : Type*} [Group G] [Group S] [Finite S]
    [Field K] (D : Geometry C G) (P : Parameters D K)
    (p f : ℕ) [CharP K p] (hp : p.Prime) (hf : 0 < f)
    (Series : C → Set (Irr S))
    (hcover : ∀ psi : Irr S, ∃ c : C, psi ∈ Series c)
    (hdisjoint : ∀ c d : C, ∀ psi : Irr S,
      psi ∈ Series c → psi ∈ Series d → c = d)
    (labels : Odd (p ^ f) → Fin 4 → Irr S)
    (hdegree : ∀ hq i,
      (labels hq i).degree = TrialityFourConstituentsR32.degree (p ^ f) i)
    (hcanonical : ∀ hq : Odd (p ^ f),
      Series (s2 D P (char_ne_two_of_odd p f hf hq)) = Set.range (labels hq))
    (chi : Irr S) :
    ∃ c : C, chi ∈ Series c ∧ (∀ d : C, chi ∈ Series d → d = c) ∧
      ((c = D.identityClass ∧ chi ∈ Series D.identityClass) ∨
        (∃ hq : Odd (p ^ f),
          c = s2 D P (char_ne_two_of_odd p f hf hq) ∧
          (∀ j : Fin 4,
            P.coordinates (P.equiv.symm (negativeParameter
              (char_ne_two_of_odd p f hf hq))) j =
                if j = 1 then 1 else (-1 : K)) ∧
          ∃! i : Fin 4, labels hq i = chi) ∨
        (ProperRow (D.row c) ∧
          ∃ L : Subgroup G, L ∈ D.Levi ∧ L ≠ ⊤ ∧ D.connectedCentralizer c ≤ L)) := by
  obtain ⟨c, hc, hunique⟩ := unique_series_class Series hcover hdisjoint chi
  refine ⟨c, hc, hunique, ?_⟩
  cases hr : D.row c with
  | J0 =>
    have he : c = D.identityClass := (D.identity_row c).mp hr
    exact Or.inl ⟨he, he ▸ hc⟩
  | J1 =>
    have hn : c ≠ D.identityClass := row_J1_nonidentity D c hr
    have hi : Isolated D c := row_J1_isolated D c hr
    have hq : Odd (p ^ f) := by
      by_contra hnot
      exact no_nonidentity_isolated_of_even D P p f hp
        (Nat.not_odd_iff_even.mp hnot) c hn hi
    exact Or.inr (Or.inl ⟨hq,
      isolated_class_eq_s2 D P (char_ne_two_of_odd p f hf hq) c hn hi,
      s2_coordinates D P (char_ne_two_of_odd p f hf hq),
      unique_character_index_of_odd D P p f hp hf hq Series (labels hq)
        (hdegree hq) (hcanonical hq) c hn hi chi hc⟩)
  | J2 =>
    exact Or.inr (Or.inr ⟨by simp [ProperRow, hr], D.proper_J2 c hr⟩)
  | J3 =>
    exact Or.inr (Or.inr ⟨by simp [ProperRow, hr], D.proper_J3 c hr⟩)
  | J4 =>
    exact Or.inr (Or.inr ⟨by simp [ProperRow, hr], D.proper_J4 c hr⟩)
  | J5 =>
    exact Or.inr (Or.inr ⟨by simp [ProperRow, hr], D.proper_J5 c hr⟩)

end Feit.TrialityOriginalSeriesLocationR55
