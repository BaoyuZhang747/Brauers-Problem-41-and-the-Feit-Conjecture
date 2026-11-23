import Feit.EvenDOuterTrialityRootCertificateR44
import Mathlib.Data.ZMod.Basic

/-! The original D4 A2 parameter normalization after the separately
derived cube-one property. The same torus parameter is encoded by its
four exponents in a chosen primitive third root. Its actual A2 root
system is identified by six roots and a nonorthogonal pair. This finite
certificate distinguishes the A1^3 six-root case and constructs an
even signed permutation sending it to (-1,1,1,0). No desired parameter
normal form or Weyl conjugacy is an input.
-/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
namespace Feit.EvenDTrialityOriginalA2ClassR51
open EvenDOuterTrialityRootCertificateR44
open EvenDTrialityA2CocharactersR43 (root pairing sign)
open scoped Matrix BigOperators

abbrev Exponents := Fin 4 → ZMod 3
def roots : Finset Vec :=
  ((Finset.univ : Finset (Fin 4 × Fin 4 × Bool × Bool)).filter
    (fun x => x.1 < x.2.1)).image (fun x => root x.1 x.2.1 x.2.2.1 x.2.2.2)
def rootValue (z : Exponents) (v : Vec) : ZMod 3 := ∑ i, (v i : ZMod 3) * z i
def zeroRoots (z : Exponents) : Finset Vec := roots.filter (fun v => rootValue z v = 0)
def zeros (z : Exponents) : Finset (Fin 4) := Finset.univ.filter (fun i => z i = 0)

/-- Six roots alone do not distinguish A2 from A1^3. The nonorthogonal
pair is essential and is supplied by the actual A2 centralizer roots. -/
theorem A2_zero_pattern : ∀ z : Exponents,
    ((zeroRoots z).card = 6 ∧
      ∃ x ∈ zeroRoots z, ∃ y ∈ zeroRoots z, pairing x y = -1) ↔
      (zeros z).card = 1 := by
  decide

def normal : Exponents := ![-1,1,1,0]
def chosenPermutation (j : Fin 4) : Fin 4 → Fin 4 := Equiv.swap j 3
def baseSigns (z : Exponents) (j : Fin 4) (i : Fin 4) : Bool :=
  decide (z i = normal (chosenPermutation j i))
def chosenSigns (z : Exponents) (j : Fin 4) (i : Fin 4) : Bool :=
  if i = j ∧ (∏ k, sign (baseSigns z j k)) ≠ 1 then !(baseSigns z j i)
  else baseSigns z j i
def signedAction (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (z : Exponents) : Exponents :=
  fun i => ∑ j, (signedPermutation p s i j : ZMod 3) * z j

/-- The unique zero coordinate can absorb the parity correction without
changing the parameter. This is the actual even-signed-permutation step. -/
theorem chosen_normalization : ∀ (z : Exponents) (j : Fin 4),
    z j = 0 → (∀ i, i ≠ j → z i ≠ 0) →
      Function.Bijective (chosenPermutation j) ∧
      (∏ i, sign (chosenSigns z j i)) = 1 ∧
      signedAction (chosenPermutation j) (chosenSigns z j) z = normal := by
  decide

theorem original_A2_exponent_normalization (z : Exponents)
    (hcard : (zeroRoots z).card = 6)
    (hA2 : ∃ x ∈ zeroRoots z, ∃ y ∈ zeroRoots z, pairing x y = -1) :
    ∃ j : Fin 4, Function.Bijective (chosenPermutation j) ∧
      (∏ i, sign (chosenSigns z j i)) = 1 ∧
      signedAction (chosenPermutation j) (chosenSigns z j) z = normal := by
  have hz := (A2_zero_pattern z).mp ⟨hcard,hA2⟩
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hz
  have hzero : z j = 0 := by
    have hm : j ∈ zeros z := by rw [hj]; simp
    exact (Finset.mem_filter.mp hm).2
  have hrest (i : Fin 4) (hi : i ≠ j) : z i ≠ 0 := by
    intro hzi
    have hm : i ∈ zeros z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzi⟩
    rw [hj] at hm
    exact hi (Finset.mem_singleton.mp hm)
  exact ⟨j,chosen_normalization z j hzero hrest⟩

end Feit.EvenDTrialityOriginalA2ClassR51
