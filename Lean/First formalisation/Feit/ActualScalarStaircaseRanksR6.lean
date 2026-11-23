import Feit.ActualScalarCosetRanksR6
import Feit.ActualScalarStaircaseFamiliesR6

/-! The actual one- and two-colour source families satisfy the original
rank identities. The full scalar stabilizer supplies k; the finite torus
and point-label equality supply all coset counting facts. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarStaircaseRanksR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem uniform_rank (lam : ScalarLabels L phi d n) (hn : 0<n)
    (c : Lˣ) (a : ℕ) (ha : 0<a)
    (hlabel : pointLabel L phi d n lam=fun x =>
      if x ∈ OrdinaryUniformRootCosetR6.coset
        (Nat.card (stabilizer (weight L phi d n lam))) c then staircase a else ⊥) :
    n=Nat.card (stabilizer (weight L phi d n lam))*(staircase a).card := by
  letI := stabilizer_finite L phi d n lam hn
  apply ActualScalarCosetRanksR6.uniform_rank L phi d n lam
    (stabilizer (weight L phi d n lam)) c (staircase a)
    (OrdinaryUniformTorusLabelR6.staircase_card_pos ha).ne'
  funext x
  have hi : c⁻¹*x ∈ stabilizer (weight L phi d n lam) ↔
      x ∈ OrdinaryUniformRootCosetR6.coset
        (Nat.card (stabilizer (weight L phi d n lam))) c :=
    Iff.of_eq (congrArg (fun H : Subgroup Lˣ => c⁻¹*x ∈ H)
      (stabilizer_roots L phi d n lam hn))
  simpa only [hi] using congrFun hlabel x

theorem unequal_rank (lam : ScalarLabels L phi d n) (hn : 0<n)
    (c e : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (he : e ∈ OrdinaryUniformRootCosetR6.coset
      (2*Nat.card (stabilizer (weight L phi d n lam))) c)
    (hne : e ∉ OrdinaryUniformRootCosetR6.coset
      (Nat.card (stabilizer (weight L phi d n lam))) c)
    (hlabel : pointLabel L phi d n lam=FiniteSourceTwoColourTorusR6.scalarColour
      (Nat.card (stabilizer (weight L phi d n lam))) c a b) :
    n=Nat.card (stabilizer (weight L phi d n lam))*
      ((staircase a).card+(staircase b).card) := by
  letI := stabilizer_finite L phi d n lam hn
  have hi (r x : Lˣ) : r⁻¹*x ∈ stabilizer (weight L phi d n lam) ↔
      x ∈ OrdinaryUniformRootCosetR6.coset
        (Nat.card (stabilizer (weight L phi d n lam))) r :=
    Iff.of_eq (congrArg (fun H : Subgroup Lˣ => r⁻¹*x ∈ H)
      (stabilizer_roots L phi d n lam hn))
  have hnot : c⁻¹*e ∉ stabilizer (weight L phi d n lam) := (hi c e).not.mpr hne
  apply ActualScalarCosetRanksR6.two_coset_rank L phi d n lam
    (stabilizer (weight L phi d n lam)) c e hnot (staircase a) (staircase b)
    (OrdinaryUniformTorusLabelR6.staircase_card_pos ha).ne'
    (OrdinaryUniformTorusLabelR6.staircase_card_pos hb).ne'
  funext x
  rw [congrFun hlabel x]
  simp only [hi c x,hi e x]
  unfold FiniteSourceTwoColourTorusR6.scalarColour
  have hu := large_coset_eq_small_union _ c e he hne
  by_cases hx : x ∈ OrdinaryUniformRootCosetR6.coset
      (Nat.card (stabilizer (weight L phi d n lam))) c
  · simp only [if_pos hx]
  · have hiff : x ∈ OrdinaryUniformRootCosetR6.coset
        (2*Nat.card (stabilizer (weight L phi d n lam))) c ↔
        x ∈ OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L phi d n lam))) e := by
      rw [hu]
      exact or_iff_right hx
    simp only [if_neg hx,hiff]

end Feit.ActualScalarStaircaseRanksR6
