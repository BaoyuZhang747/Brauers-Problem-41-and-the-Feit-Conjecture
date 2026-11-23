import Feit.ScalarLabelWeightedSupportR6

/-! The literal uniform/unequal family classification for actual original
finite-torus scalar labels. Geometry enters only as the explicitly stated
one-orbit or graph-fixed two-orbit condition, not as a hidden input. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarStaircaseFamiliesR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem uniform_family (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (c : Lˣ) (hc : c ∈ support (weight L phi d n lam))
    (horbit : ∀ x ∈ support (weight L phi d n lam),
      c⁻¹*x ∈ stabilizer (weight L phi d n lam)) :
    ∃ a, 0<a ∧
      pointLabel L phi d n lam=(fun x =>
        if x ∈ OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L phi d n lam))) c then staircase a else ⊥) ∧
      OrdinaryUniformRootCosetR6.Stable phi
        (Nat.card (stabilizer (weight L phi d n lam))) c := by
  exact WeightedStaircaseFamiliesR6.uniform_family (pointLabel L phi d n lam) _
    (stabilizer_roots L phi d n lam hn) c hc
    (fun x _ => staircase_point_labels L phi d n lam hstairs x)
    horbit phi (weight_frobenius L phi d n lam)

theorem unequal_family (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (z c e : Lˣ) (hc : c ∈ support (weight L phi d n lam))
    (he : e ∈ support (weight L phi d n lam))
    (hne : c⁻¹*e ∉ stabilizer (weight L phi d n lam))
    (hgraph : ∀ x ∈ support (weight L phi d n lam),
      graphFixed (stabilizer (weight L phi d n lam)) z x) :
    ∃ c' : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
      pointLabel L phi d n lam=FiniteSourceTwoColourTorusR6.scalarColour
        (Nat.card (stabilizer (weight L phi d n lam))) c' a b ∧
      OrdinaryUniformRootCosetR6.Stable phi
        (Nat.card (stabilizer (weight L phi d n lam))) c' := by
  have hnot : e ∉ OrdinaryUniformRootCosetR6.coset
      (Nat.card (stabilizer (weight L phi d n lam))) c := by
    intro h
    apply hne
    rw [stabilizer_roots L phi d n lam hn]
    exact h
  exact WeightedStaircaseFamiliesR6.unequal_family (pointLabel L phi d n lam) _
    (stabilizer_roots L phi d n lam hn) z c e hc he hnot hgraph
    (fun x _ => staircase_point_labels L phi d n lam hstairs x)
    phi (weight_frobenius L phi d n lam)

end Feit.ActualScalarStaircaseFamiliesR6
