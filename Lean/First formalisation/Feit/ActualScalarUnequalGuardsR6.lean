import Feit.ScalarLabelWeightedSupportR6
import Mathlib.FieldTheory.Finite.Basic

/-! The graph-fixed two-coset case forces odd characteristic and the
precise numerical guards of the unequal staircase proposition. -/

noncomputable section
namespace Feit.ActualScalarUnequalGuardsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (hn : 0<n)
  (z c e : Lˣ) (hc : c ∈ support (weight L phi d n lam))
  (he : e ∈ support (weight L phi d n lam))
  (hne : c⁻¹*e ∉ stabilizer (weight L phi d n lam))
  (hgraph : ∀ x ∈ support (weight L phi d n lam),
    graphFixed (stabilizer (weight L phi d n lam)) z x)
  (p : ℕ) [Fact p.Prime] [CharP L p]

include hn hc he hne hgraph in
theorem characteristic_ne_two : p≠2 := by
  intro hp
  subst p
  have hH := stabilizer_roots L phi d n lam hn
  have hgc : graphFixed (rootsOfUnity (Nat.card (stabilizer (weight L phi d n lam))) L) z c := by
    rw [← hH]
    exact hgraph c hc
  have hge : graphFixed (rootsOfUnity (Nat.card (stabilizer (weight L phi d n lam))) L) z e := by
    rw [← hH]
    exact hgraph e he
  have hs := WeightedGraphSupportClassificationR6.graph_fixed_has_one_coset_char_two _ hgc hge
  apply hne
  rw [hH]
  exact hs

include hn hc he hne hgraph in
theorem two_order_coprime : (2*Nat.card (stabilizer (weight L phi d n lam))).Coprime p := by
  have hp := (Fact.out : p.Prime).odd_of_ne_two
    (characteristic_ne_two L phi d n lam hn z c e hc he hne hgraph p)
  exact hp.coprime_two_left.mul_left (stabilizer_order_coprime L phi d n lam hn p)

include hn hc he hne hgraph p in
theorem base_card_odd (F : Type*) [Field F] [Finite F] [Algebra F L] : Odd (Nat.card F) := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Fintype F := Fintype.ofFinite _
  obtain ⟨r,_,hr⟩ := FiniteField.card F p
  rw [Nat.card_eq_fintype_card,hr]
  exact ((Fact.out : p.Prime).odd_of_ne_two
    (characteristic_ne_two L phi d n lam hn z c e hc he hne hgraph p)).pow

end Feit.ActualScalarUnequalGuardsR6
