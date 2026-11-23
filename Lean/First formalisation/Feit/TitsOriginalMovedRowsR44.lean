import Feit.TitsMovedTableFieldsR37
import Feit.TitsAutomorphismGeometryR37

/-! The literal 22 ATLAS row positions for the Tits group (Lean indices
are zero-based). The outer action swaps the five displayed pairs. Original
moved-row inertia is derived from that action and index two, then the retained
five literal-field constructions are applied to the SAME row character.
This is an original table application, not a reconstruction of the ATLAS. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TitsOriginalMovedRowsR44
open scoped BigOperators

inductive MovedKind where
  | negativeTwo | positiveThree | positiveTwo | rational | positiveThirteen
  deriving DecidableEq, Fintype
inductive RowKind where
  | moved : MovedKind → RowKind
  | rationalFixed | cubicFixed | gaussianFixed
  deriving DecidableEq, Fintype

def rowKind (i : Fin 22) : RowKind :=
  match i.val with
  | 1 | 2 => .moved .negativeTwo
  | 11 | 12 => .moved .positiveThree
  | 15 | 16 => .moved .positiveTwo
  | 17 | 18 => .moved .rational
  | 20 | 21 => .moved .positiveThirteen
  | 6 => .cubicFixed
  | 3 | 4 | 9 | 10 | 19 => .gaussianFixed
  | _ => .rationalFixed

def outsideRow (i : Fin 22) : Fin 22 :=
  match i.val with
  | 1 => 2 | 2 => 1 | 11 => 12 | 12 => 11 | 15 => 16 | 16 => 15
  | 17 => 18 | 18 => 17 | 20 => 21 | 21 => 20 | _ => i

theorem moved_row_changes : ∀ (i : Fin 22) (k : MovedKind),
    rowKind i = .moved k → outsideRow i ≠ i := by decide

theorem row_census :
    Fintype.card {i : Fin 22 // ∃ k, rowKind i = .moved k} = 10 ∧
    Fintype.card {i : Fin 22 // rowKind i = .rationalFixed} = 6 ∧
    Fintype.card {i : Fin 22 // rowKind i = .cubicFixed} = 1 ∧
    Fintype.card {i : Fin 22 // rowKind i = .gaussianFixed} = 5 := by decide

def LiteralField (k : MovedKind) (K : IntermediateField ℚ ℂ) : Prop :=
  match k with
  | .negativeTwo => ∃ a : ℂ, a ^ 2 = -2 ∧ K = IntermediateField.adjoin ℚ {a}
  | .positiveThree => ∃ a : ℂ, a ^ 2 = 3 ∧ K = IntermediateField.adjoin ℚ {a}
  | .positiveTwo => ∃ a : ℂ, a ^ 2 = 2 ∧ K = IntermediateField.adjoin ℚ {a}
  | .rational => K = ⊥
  | .positiveThirteen => ∃ a : ℂ, a ^ 2 = 13 ∧ K = IntermediateField.adjoin ℚ {a}

/-- Actual original row trace and outside permutation derive its inner inertia. -/
theorem original_moved_stabilizer
    {G : Type} [Group G] [Finite G]
    (rows : Fin 22 ≃ Irr G)
    (hindex : (innerAutomorphisms G).index = 2)
    (a : MulAut G) (ha : a ∉ innerAutomorphisms G)
    (haction : ∀ i g, rows (outsideRow i) (a g) = rows i g)
    (i : Fin 22) (k : MovedKind) (hi : rowKind i = .moved k) :
    (rows i).realization.automorphismStabilizer = innerAutomorphisms G := by
  have hnot : a ∉ (rows i).realization.automorphismStabilizer := by
    intro hfixed
    have he : rows (outsideRow i) = rows i := by
      apply Irr.ext
      intro g
      obtain ⟨x,rfl⟩ := a.surjective g
      have hx : rows i (a x) = rows i x := by
        simpa only [Irr.realization_character] using hfixed x
      exact (haction i x).trans hx.symm
    exact moved_row_changes i k hi (rows.injective he)
  exact (TitsAutomorphismGeometryR37.index_two_full_stabilizer
    (innerAutomorphisms G) (rows i).realization.automorphismStabilizer hindex
    (rows i).realization.inner_le_automorphismStabilizer a ha).2 hnot

/-- Each of the ten original moved rows uses the retained actual cyclic lower. -/
theorem original_moved_relation
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G) (rows : Fin 22 ≃ Irr G)
    (hindex : (innerAutomorphisms G).index = 2)
    (a : MulAut G) (ha : a ∉ innerAutomorphisms G)
    (haction : ∀ i g, rows (outsideRow i) (a g) = rows i g)
    (i : Fin 22) (k : MovedKind) (hi : rowKind i = .moved k)
    (hfield : LiteralField k (rows i).field)
    (h8 : ∃ x : G, orderOf x = 8) (h12 : ∃ x : G, orderOf x = 12)
    (h13 : ∃ x : G, orderOf x = 13)
    (z : ℂ) (hz : z ^ 13 = 1)
    (hperiod : (2 * (∑ j ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), z ^ j) + 1) ^ 2 = 13)
    (hB : BrauerRealisationInput G) :
    ∃ (m : ℕ) (x : G), orderOf x = m ∧ (m = 8 ∨ m = 12 ∨ m = 1 ∨ m = 13) ∧
      ∃ D : CyclotomicMatchedPairRealization G (rows i).realization
          (rows i).realization.automorphismStabilizer,
        D.ambient = G ∧ HEq D.lower (Subgroup.zpowers x) ∧
        D.pair.lowerDimension = 1 ∧ D.pair.alpha.degree = 1 ∧
        D.pair.alpha.field = cyclotomicField m := by
  have hs := original_moved_stabilizer rows hindex a ha haction i k hi
  rw [hs]
  apply TitsMovedTableFieldsR37.exists_from_five_literal_fields
    (rows i).realization hnonabelian h8 h12 h13 ?_ z hz hperiod hB
  have hf : LiteralField k (rows i).realization.field := by
    simpa only [Irr.realization_field] using hfield
  cases k with
  | negativeTwo => exact Or.inl hf
  | positiveThree => exact Or.inr (Or.inl hf)
  | positiveTwo => exact Or.inr (Or.inr (Or.inl hf))
  | rational => exact Or.inr (Or.inr (Or.inr (Or.inl hf)))
  | positiveThirteen => exact Or.inr (Or.inr (Or.inr (Or.inr hf)))

end Feit.TitsOriginalMovedRowsR44
