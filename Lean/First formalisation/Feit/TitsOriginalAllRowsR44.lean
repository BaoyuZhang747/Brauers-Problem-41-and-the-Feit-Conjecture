import Feit.TitsOriginalFixedSourceR44
import Feit.TitsOriginalMovedRowsR44

/-! The full original 22-row Tits application. The table supplies the actual
ATLAS bijection, outside permutation, five moved-row fields and twelve actual
extension traces/fields. The local source records are the published original
subgroup data. The proof chooses the original chi's row, derives its inertia,
applies the existing constructions and returns to that unchanged character.
No all-row matched conclusion or family source alternative is an input.
This is conditional on precise published table and subgroup interpretations;
it does not reconstruct their background classification. -/
noncomputable section
set_option Elab.async false
namespace Feit.TitsOriginalAllRowsR44
open TitsOriginalFixedSourceR44 TitsOriginalMovedRowsR44
open scoped BigOperators

structure TableSource (G : Type) [Group G] where
  rows : Fin 22 ≃ Irr G
  outside : MulAut G
  outside_not_inner : outside ∉ innerAutomorphisms G
  outside_action : ∀ i g, rows (outsideRow i) (outside g) = rows i g
  moved_fields : ∀ i k, rowKind i = .moved k → LiteralField k (rows i).field
  rational_extension : ∀ i, rowKind i = .rationalFixed →
    ∃ X : OrdinaryIrreducibleCharacter (MulAut G),
      (∀ g, X.character (MulAut.conj g) = (rows i).realization.character g) ∧ X.field = ⊥
  cubic_extension : ∀ i, rowKind i = .cubicFixed →
    ∃ X : OrdinaryIrreducibleCharacter (MulAut G),
      (∀ g, X.character (MulAut.conj g) = (rows i).realization.character g) ∧
      ∃ a : ℂ, a ^ 2 = -3 ∧ X.field = IntermediateField.adjoin ℚ {a}
  gaussian_extension : ∀ i, rowKind i = .gaussianFixed →
    ∃ X : OrdinaryIrreducibleCharacter (MulAut G),
      (∀ g, X.character (MulAut.conj g) = (rows i).realization.character g) ∧
      X.field = IntermediateField.adjoin ℚ {Complex.I}

/-- Every actual Tits character obtains its full-stabilizer matched relation
with a one-dimensional lower representation. All branch arguments are reused. -/
theorem original_all_twenty_two
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G)
    (hGcard : Nat.card G = 17971200)
    (hindex : (innerAutomorphisms G).index = 2)
    (table : TableSource G)
    (h8 : ∃ x : G, orderOf x = 8) (h12 : ∃ x : G, orderOf x = 12)
    (h13 : ∃ x : G, orderOf x = 13)
    (h4out : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 4)
    (h12out : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 12)
    (houter : ∀ g : MulAut G, g ∉ innerAutomorphisms G → orderOf g ≠ 2)
    (hclasses : ∀ u : innerAutomorphisms G, orderOf u = 2 →
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 10240 ∨
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 1536)
    (localSource : GaussianLocalSource G)
    (z : ℂ) (hz : z ^ 13 = 1)
    (hperiod : (2 * (∑ j ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), z ^ j) + 1) ^ 2 = 13)
    (hB : BrauerRealisationInput G) (hBA : BrauerRealisationInput (MulAut G))
    (chi : Irr G) :
    ∃ D : CyclotomicMatchedPairRealization G chi.realization chi.realization.automorphismStabilizer,
      D.pair.lowerDimension = 1 := by
  let i := table.rows.symm chi
  have he : table.rows i = chi := table.rows.apply_symm_apply chi
  suffices h : ∃ D : CyclotomicMatchedPairRealization G (table.rows i).realization
      (table.rows i).realization.automorphismStabilizer, D.pair.lowerDimension = 1 by
    rw [he] at h
    exact h
  cases hk : rowKind i with
  | moved k =>
    obtain ⟨m,x,_,_,D,_,_,hd,_,_⟩ := original_moved_relation hnonabelian table.rows
      hindex table.outside table.outside_not_inner table.outside_action i k hk
      (table.moved_fields i k hk) h8 h12 h13 z hz hperiod hB
    exact ⟨D,hd⟩
  | rationalFixed =>
    obtain ⟨X,hX,hf⟩ := table.rational_extension i hk
    obtain ⟨D,_,hd,_⟩ := original_cyclic_fixed_relation hnonabelian hindex
      (table.rows i).realization X hX h4out h12out (Or.inl hf) hBA
    exact ⟨D,hd⟩
  | cubicFixed =>
    obtain ⟨X,hX,hf⟩ := table.cubic_extension i hk
    obtain ⟨D,_,hd,_⟩ := original_cyclic_fixed_relation hnonabelian hindex
      (table.rows i).realization X hX h4out h12out (Or.inr hf) hBA
    exact ⟨D,hd⟩
  | gaussianFixed =>
    obtain ⟨X,hX,hf⟩ := table.gaussian_extension i hk
    obtain ⟨D,_,_,hd,_⟩ := original_gaussian_fixed_relation hnonabelian hindex hGcard
      houter hclasses localSource (table.rows i).realization X hX hf h4out hBA
    exact ⟨D,hd⟩

end Feit.TitsOriginalAllRowsR44
