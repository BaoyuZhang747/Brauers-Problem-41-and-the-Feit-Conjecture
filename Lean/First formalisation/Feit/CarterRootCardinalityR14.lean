import Feit.CarterSplitRootCarrierR14
import Mathlib.SetTheory.Cardinal.Finite

/-! WORK only. Cardinality is proved from the SAME root parametrizations and a
literal bijective ordered multiplication map. The Carter product geometry below
is an UNINHABITED proposition/signature, not a registered input or theorem.
The parent carrier remains import-blocked; no installation or submission here. -/
noncomputable section
open scoped Classical BigOperators

namespace Feit.CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} {C : RootCoordinates P b D}
  {k : Type*} [Field k] [Fintype k]

namespace SplitFieldPinning
variable (pin : SplitFieldPinning C k)

/-- An actual bijection, with forward map the original root parameter map. -/
def rootParameterEquiv (a : I) : k ≃ C.rootGroup a :=
  Equiv.ofBijective
    (fun t => ⟨pin.x a (Multiplicative.ofAdd t), by
      rw [← pin.range_eq a]
      exact ⟨Multiplicative.ofAdd t, rfl⟩⟩)
    (by
      constructor
      · intro t u h
        exact congrArg Multiplicative.toAdd (pin.injective a (congrArg Subtype.val h))
      · rintro ⟨g, hg⟩
        rw [← pin.range_eq a] at hg
        rcases hg with ⟨t, ht⟩
        refine ⟨Multiplicative.toAdd t, ?_⟩
        apply Subtype.ext
        exact ht)

include pin in
theorem rootGroup_card (a : I) : Nat.card (C.rootGroup a) = Fintype.card k := by
  calc
    Nat.card (C.rootGroup a) = Nat.card k :=
      (Nat.card_congr (pin.rootParameterEquiv a)).symm
    _ = Fintype.card k := Nat.card_eq_fintype_card

end SplitFieldPinning

/-- Ordered multiplication in G, retaining each actual original root subgroup. -/
def rootFactorProduct (C : RootCoordinates P b D) (l : List I)
    (x : (i : Fin l.length) → C.rootGroup (l.get i)) : G :=
  (List.ofFn (fun i => (x i : G))).prod

/-- The same multiplication map with its literal inversion-group codomain. -/
def inversionFactorMap (C : RootCoordinates P b D) (w : D.W) (l : List I)
    (hmem : ∀ x : (i : Fin l.length) → C.rootGroup (l.get i),
      rootFactorProduct C l x ∈ C.inversionU w) :
    ((i : Fin l.length) → C.rootGroup (l.get i)) → C.inversionU w :=
  fun x => ⟨rootFactorProduct C l x, hmem x⟩

/-- Exact OLD geometry obligation: Carter2.5.16 and inversion-count/length.
Neither a cardinality equation nor an averaging or normalized gallery law is data.
There is no inhabitant of this proposition asserted in this module. -/
def InversionProductGeometry (C : RootCoordinates P b D) : Prop :=
  ∀ w : D.W, ∃ l : List I, l.Nodup ∧
    (∀ a : I, a ∈ l ↔ b.IsPos a ∧ ¬ b.IsPos (C.act w a)) ∧
    l.length = C.coxeter.length w ∧
    ∃ hmem : ∀ x : (i : Fin l.length) → C.rootGroup (l.get i),
      rootFactorProduct C l x ∈ C.inversionU w,
      Function.Bijective (inversionFactorMap C w l hmem)

/-- Candidate old-fact signature only; no new input or proof is supplied. -/
def InversionProductGeometrySignature (C : RootCoordinates P b D) (p : ℕ) : Prop :=
  StructuralDomain C p → InversionProductGeometry C

/-- Counting a literal bijective product map; uniqueness is essential. -/
theorem inversion_card_of_bijective (pin : SplitFieldPinning C k)
    (w : D.W) (l : List I)
    (hmem : ∀ x : (i : Fin l.length) → C.rootGroup (l.get i),
      rootFactorProduct C l x ∈ C.inversionU w)
    (hbij : Function.Bijective (inversionFactorMap C w l hmem))
    (hlen : l.length = C.coxeter.length w) :
    Nat.card (C.inversionU w) = (Fintype.card k) ^ C.coxeter.length w := by
  calc
    Nat.card (C.inversionU w) =
        Nat.card ((i : Fin l.length) → C.rootGroup (l.get i)) :=
      (Nat.card_congr (Equiv.ofBijective (inversionFactorMap C w l hmem) hbij)).symm
    _ = ∏ i : Fin l.length, Nat.card (C.rootGroup (l.get i)) := Nat.card_pi
    _ = (Fintype.card k) ^ l.length := by
      simp only [pin.rootGroup_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (Fintype.card k) ^ C.coxeter.length w := by rw [hlen]

/-- The old product-geometry witness is explicit, and remains to be established. -/
theorem inversion_card_of_geometry (pin : SplitFieldPinning C k)
    (hgeom : InversionProductGeometry C) (w : D.W) :
    Nat.card (C.inversionU w) = (Fintype.card k) ^ C.coxeter.length w := by
  rcases hgeom w with ⟨l, _hnodup, _hinversions, hlen, hmem, hbij⟩
  exact inversion_card_of_bijective pin w l hmem hbij hlen

end Feit.CarterSplitRootCarrierR14
