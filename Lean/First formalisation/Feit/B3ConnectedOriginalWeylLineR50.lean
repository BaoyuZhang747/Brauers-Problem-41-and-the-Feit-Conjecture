import Feit.B3LinearOriginalWeylLineR50
import Feit.B3LinearOriginalRootLengthsR50

/-! The literal quadratic line eta(t2*t3) has all coordinate inversions
in its stabilizer, and a permutation stabilizes it exactly when it fixes
the excluded first coordinate. This gives the original sixteen signed
coordinates. The original torus/normalizer identification and the universal
HL supported-basis dictionary remain separate source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalWeylLineR50
open B3LinearOriginalWeylLineR50 B3LinearOriginalRootLengthsR50

variable {H A : Type*} [CommGroup H] [CommGroup A]

def coordinateLine (eta : H →* A) (a : Fin 3 → H) : A := eta (a 1 * a 2)

def signedCoordinates (w : Equiv.Perm (Fin 3)) (c : Fin 3 → Bool)
    (a : Fin 3 → H) : Fin 3 → H :=
  invertCoordinates c (fun i => a (w i))

variable (eta : H →* A) (hquad : ∀ x : H, eta x ^ 2 = 1)

include hquad in
theorem original_inverse (x : H) : eta x⁻¹ = eta x := by
  rw [map_inv]
  exact inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hquad x)

include hquad in
theorem original_signed_line (w : Equiv.Perm (Fin 3)) (c : Fin 3 → Bool)
    (a : Fin 3 → H) :
    coordinateLine eta (signedCoordinates w c a) = eta (a (w 1)) * eta (a (w 2)) := by
  have hi (i : Fin 3) : eta (signedCoordinates w c a i) = eta (a (w i)) := by
    dsimp only [signedCoordinates, invertCoordinates]
    split_ifs
    · exact original_inverse eta hquad _
    · rfl
  exact (map_mul eta _ _).trans (congrArg₂ (fun x y => x*y) (hi 1) (hi 2))

private theorem permutation_blocks :
    ∀ w : Equiv.Perm (Fin 3),
      (w 0 = 0 → (w 1 = 1 ∧ w 2 = 2) ∨ (w 1 = 2 ∧ w 2 = 1)) ∧
      (w 0 ≠ 0 → (w 1 = 0 ∧ w 2 ≠ 0) ∨ (w 2 = 0 ∧ w 1 ≠ 0)) := by
  decide

include hquad in
theorem original_signed_permutation_stabilizer (g : H) (hg : eta g ≠ 1)
    (w : Equiv.Perm (Fin 3)) (c : Fin 3 → Bool) :
    (∀ a : Fin 3 → H, coordinateLine eta (signedCoordinates w c a) =
      coordinateLine eta a) ↔ w 0 = 0 := by
  constructor
  · intro h
    by_contra hw
    let a : Fin 3 → H := fun i => if i=0 then g else 1
    have hh := h a
    rw [original_signed_line eta hquad] at hh
    rcases (permutation_blocks w).2 hw with ⟨h1,h2⟩ | ⟨h2,h1⟩
    · exact hg (by simpa [a, coordinateLine, h1, h2] using hh)
    · exact hg (by simpa [a, coordinateLine, h1, h2] using hh)
  · intro hw a
    rw [original_signed_line eta hquad]
    rcases (permutation_blocks w).1 hw with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp only [h1, h2, coordinateLine, map_mul]
    · simp only [h1, h2, coordinateLine, map_mul, mul_comm]

/-- Three independent signs and the permutation of the two included coordinates. -/
abbrev SignedFixer := {wc : Equiv.Perm (Fin 3) × (Fin 3 → Bool) // wc.1 0 = 0}

theorem original_coordinate_count : Fintype.card SignedFixer = 16 := by
  decide

def lineStabilizer := {wc : Equiv.Perm (Fin 3) × (Fin 3 → Bool) //
  ∀ a : Fin 3 → H, coordinateLine eta (signedCoordinates wc.1 wc.2 a) = coordinateLine eta a}

include hquad in
theorem original_stabilizer_card (g : H) (hg : eta g ≠ 1) :
    Nat.card (lineStabilizer eta) = 16 := by
  let e : lineStabilizer eta ≃ SignedFixer := Equiv.subtypeEquivRight
    (fun wc => original_signed_permutation_stabilizer eta hquad g hg wc.1 wc.2)
  exact (Nat.card_congr e).trans (by
    rw [Nat.card_eq_fintype_card]
    exact original_coordinate_count)

/-- The original B1 and B2 simple reflections in the ambient B3 coordinates. -/
def firstSign (v : RootVector) : RootVector := ![-v 0, v 1, v 2]
def lastSwap (v : RootVector) : RootVector := ![v 0, v 2, v 1]
def lastSign (v : RootVector) : RootVector := ![v 0, v 1, -v 2]

theorem original_simple_lengths :
    negativeCount firstSign = 5 ∧ negativeCount lastSwap = 1 ∧ negativeCount lastSign = 1 := by
  decide

theorem original_simple_relations (v : RootVector) :
    firstSign (firstSign v)=v ∧ lastSwap (lastSwap v)=v ∧ lastSign (lastSign v)=v ∧
    firstSign (lastSwap v)=lastSwap (firstSign v) ∧
    firstSign (lastSign v)=lastSign (firstSign v) ∧
    lastSwap (lastSign (lastSwap (lastSign v))) =
      lastSign (lastSwap (lastSign (lastSwap v))) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> funext i <;>
    fin_cases i <;> simp [firstSign, lastSwap, lastSign]

set_option pp.maxSteps 20000
#check coordinateLine
#check signedCoordinates
#check original_inverse
#check original_signed_line
#check original_signed_permutation_stabilizer
#check original_coordinate_count
#check lineStabilizer
#check original_stabilizer_card
#check firstSign
#check lastSwap
#check lastSign
#check original_simple_lengths
#check original_simple_relations
end Feit.B3ConnectedOriginalWeylLineR50
