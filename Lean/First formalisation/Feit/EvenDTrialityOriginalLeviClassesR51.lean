import Feit.EvenDOuterTrialityRootCertificateR44
import Mathlib.Data.Finset.Powerset

/-! The finite root portion of the original D4 triality dispatch (O2).
Every proper standard simple subset has one of the six displayed shapes.
The three outer-node A1^2 and three deleted-outer-node A3 representatives
are pairwise nonconjugate under the literal even signed permutations.
The actual pinned triality and graph involution act naturally on their
three labels. General Levi conjugacy and the actual algebraic root datum
are precise published inputs; no original parameter classification or
whole character-triple conclusion is assumed here.
-/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Feit.EvenDTrialityOriginalLeviClassesR51
open EvenDOuterTrialityRootCertificateR44
open EvenDTrialityA2CocharactersR43 (pairing sign)
open scoped Matrix BigOperators

def outerNode : Fin 3 → Fin 4 := ![0,2,3]
def simple : Fin 4 → Vec :=
  ![![1,-1,0,0], ![0,1,-1,0], ![0,0,1,-1], ![0,0,1,1]]
def outerRoot (j : Fin 3) : Vec := simple (outerNode j)
def a1SquaredSimple (j : Fin 3) : Finset (Fin 4) :=
  (Finset.univ.erase j).image outerNode
def a3Simple (j : Fin 3) : Finset (Fin 4) := insert 1 (a1SquaredSimple j)

/-- Types empty, A1, A2, A1^2, A1^3 and A3, respectively. The graph of
the displayed simple system identifies these literal subsets with those
root-system types; that dictionary is not a new classification premise. -/
theorem proper_simple_subset (I : Finset (Fin 4)) (hI : I ≠ Finset.univ) :
    I = ∅ ∨ (∃ i, I = {i}) ∨ (∃ j, I = {1,outerNode j}) ∨
      (∃ j, I = a1SquaredSimple j) ∨ I = {0,2,3} ∨ (∃ j, I = a3Simple j) := by
  revert I
  decide

def a1SquaredRoots (j : Fin 3) : Finset Vec :=
  ((Finset.univ.erase j).image outerRoot) ∪
    ((Finset.univ.erase j).image fun i => -outerRoot i)

/-- These are the exact four roots in each standard A1^2 subsystem.
The omitted label distinguishes the three Weyl classes. -/
theorem a1_squared_classes_distinct :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      Function.Bijective p → (∏ i, sign (s i)) = 1 →
      ∀ j k : Fin 3,
        (a1SquaredRoots j).image (signedPermutation p s).mulVec = a1SquaredRoots k →
        j = k := by
  decide

/-- Norm-squared4 perpendicular vectors for the three standard A3
hyperplanes. Equal normalization is essential for the sign-only test. -/
def a3Normal : Fin 3 → Vec :=
  ![![2,0,0,0], ![1,1,1,-1], ![1,1,1,1]]

theorem a3_normal_pairings (j : Fin 3) (i : Fin 4) :
    pairing (simple i) (a3Normal j) = 0 ↔ i ∈ a3Simple j := by
  revert j i
  decide

theorem a3_normal_norm (j : Fin 3) : pairing (a3Normal j) (a3Normal j) = 4 := by
  revert j
  decide

/-- An orthogonal map carrying the root hyperplanes carries these equal
length perpendicular vectors up to sign. The literal Weyl matrices cannot
do so between different deleted-node labels. -/
theorem a3_classes_distinct :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      Function.Bijective p → (∏ i, sign (s i)) = 1 →
      ∀ j k : Fin 3,
        ((signedPermutation p s).mulVec (a3Normal j) = a3Normal k ∨
          (signedPermutation p s).mulVec (a3Normal j) = -a3Normal k) →
        j = k := by
  decide

def trialityLabel : Fin 3 → Fin 3 := ![1,2,0]
def involutionLabel : Fin 3 → Fin 3 := ![0,2,1]
def involutionMatrix : Mat :=
  !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,-1]

theorem a1_squared_graph_actions (j : Fin 3) :
    (a1SquaredRoots j).image gammaNumerator.mulVec =
        (a1SquaredRoots (trialityLabel j)).image (fun v => 2 • v) ∧
      (a1SquaredRoots j).image involutionMatrix.mulVec =
        a1SquaredRoots (involutionLabel j) := by
  revert j
  decide

theorem a3_graph_actions (j : Fin 3) :
    gammaNumerator.mulVec (a3Normal j) = 2 • a3Normal (trialityLabel j) ∧
      involutionMatrix.mulVec (a3Normal j) = a3Normal (involutionLabel j) := by
  revert j
  decide

theorem triality_has_no_fixed_class (j : Fin 3) : trialityLabel j ≠ j := by
  revert j
  decide

end Feit.EvenDTrialityOriginalLeviClassesR51
