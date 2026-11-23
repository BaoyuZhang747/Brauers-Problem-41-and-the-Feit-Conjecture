import Feit.EvenDTrialityA2CocharactersR43

/-! The finite root calculation in ED4-O15 of red:even-d4-triality.
The retained R42 calculation was exact Python arithmetic, not a Lean proof.
Here every even signed permutation and both outer triality orientations are
checked by kernel reduction. The corrected R43 triality matrix is reused.

Write A = 2 w gamma and P = 4 I + 2 A + A^2. For an order-three action,
P = 4(1 + a + a^2). If this norm is nonzero, it kills no D4 root and yields
an explicit integral regular fixed vector. This supplies the regular chamber
part of the manuscript argument. The zero-norm parameter obstruction, the
original Weyl/outer-actor identification, and passage from cocharacters to
parabolics remain separate; no algebraic group classification is assumed or
claimed proved by this finite certificate. -/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Feit.EvenDOuterTrialityRootCertificateR44
open scoped Matrix BigOperators
open EvenDTrialityA2CocharactersR43 (root pairing sign)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ
abbrev Vec := Fin 4 → ℤ

/-- Twice the corrected original triality matrix. -/
def gammaNumerator : Mat :=
  !![1,1,1,1; 1,1,-1,-1; 1,-1,1,-1; -1,1,1,-1]

theorem gammaNumerator_original (i j : Fin 4) :
    (gammaNumerator i j : ℚ) =
      2 * EvenDTrialityA2CocharactersR43.gamma i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [gammaNumerator, EvenDTrialityA2CocharactersR43.gamma]

theorem gammaNumerator_orthogonal :
    gammaNumerator * gammaNumerator.transpose = 4 • (1 : Mat) := by
  decide

/-- Columns are the signed coordinate images. Bijectivity and even sign
product are explicit, so the finite domain contains every D4 Weyl element. -/
def signedPermutation (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) : Mat :=
  fun i j => if i = p j then sign (s j) else 0

def outerNumerator (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool) : Mat :=
  signedPermutation p s *
    (if reverse then gammaNumerator.transpose else gammaNumerator)

def normNumerator (A : Mat) : Mat := 4 • (1 : Mat) + 2 • A + A * A

def seed (k : Fin 4) : Vec := ![1, (k.val : ℤ), (k.val : ℤ)^2, (k.val : ℤ)^3]

def regularWitness (A : Mat) (k : Fin 4) : Vec := (normNumerator A).mulVec (seed k)

/-- The literal finite certificate covers both graph-three cosets. No
external result of Python or native evaluation is used as a theorem. -/
theorem finite_certificate :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool),
      Function.Bijective p → (∏ j, sign (s j)) = 1 →
      let A := outerNumerator p s reverse
      A * A * A = 8 • (1 : Mat) →
      normNumerator A = 0 ∨
        ((∀ (i j : Fin 4), i < j → ∀ (u v : Bool),
          (normNumerator A).mulVec (root i j u v) ≠ 0) ∧
         ∃ k : Fin 4,
          A.mulVec (regularWitness A k) = 2 • regularWitness A k ∧
          ∀ (i j : Fin 4), i < j → ∀ (u v : Bool),
            pairing (root i j u v) (regularWitness A k) ≠ 0) := by
  decide

/-- For the original even signed-permutation coordinates, nonzero norm
produces the required regular integral fixed cocharacter. -/
theorem exists_regular_fixed
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool)
    (hp : Function.Bijective p) (hs : (∏ j, sign (s j)) = 1)
    (hcube : outerNumerator p s reverse * outerNumerator p s reverse *
      outerNumerator p s reverse = 8 • (1 : Mat))
    (hnorm : normNumerator (outerNumerator p s reverse) ≠ 0) :
    ∃ k : Fin 4,
      (outerNumerator p s reverse).mulVec
          (regularWitness (outerNumerator p s reverse) k) =
        2 • regularWitness (outerNumerator p s reverse) k ∧
      ∀ (i j : Fin 4), i < j → ∀ (u v : Bool),
        pairing (root i j u v) (regularWitness (outerNumerator p s reverse) k) ≠ 0 := by
  exact ((finite_certificate p s reverse hp hs hcube).resolve_left hnorm).2

/-- The pinned A1 parabolic vector used after conjugating the fixed root
to alpha2. This is distinct from the already proved A2 cocharacter case. -/
def a1Parabolic : Vec := ![2,1,1,0]

theorem a1Parabolic_fixed : gammaNumerator.mulVec a1Parabolic = 2 • a1Parabolic := by
  decide

theorem a1Parabolic_zero_roots (i j : Fin 4) (hij : i < j) (u v : Bool) :
    pairing (root i j u v) a1Parabolic = 0 ↔ i = 1 ∧ j = 2 ∧ u ≠ v := by
  revert i j u v
  decide

end Feit.EvenDOuterTrialityRootCertificateR44
