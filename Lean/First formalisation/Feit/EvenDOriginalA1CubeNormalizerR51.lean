import Feit.EvenDOuterTrialityRootCertificateR44

/-! The original A1^3 Levi normalizer in D4. All matrices act on the SAME
integer coordinates e1,e2,e3,e4 as the retained signed-permutation model.
The eight parabolic words are the products of the three displayed simple
reflections. Their line-action kernel and the additional reflection in
b=e1+e2 give the original quotient of order two. Identifying these literal
matrices with the actual Weyl group and applying Chevalley commutators is
the precise original root-datum application, not a new chosen group model. -/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Feit.EvenDOriginalA1CubeNormalizerR51
open scoped Matrix BigOperators
open EvenDOuterTrialityRootCertificateR44 (Mat Vec signedPermutation)
open EvenDTrialityA2CocharactersR43 (root pairing sign)

def alpha : Fin 3 → Vec :=
  ![![1,-1,0,0], ![0,0,1,-1], ![0,0,1,1]]

def subsystemRoot : Fin 6 → Vec :=
  ![![1,-1,0,0], ![-1,1,0,0], ![0,0,1,-1],
    ![0,0,-1,1], ![0,0,1,1], ![0,0,-1,-1]]

def b : Vec := ![1,1,0,0]

def simpleReflection : Fin 3 → Mat :=
  ![!![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,1,0],
    !![1,0,0,0; 0,1,0,0; 0,0,0,-1; 0,0,-1,0]]

def bReflection : Mat :=
  !![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1]

def parabolicWord (a : Fin 3 → Bool) : Mat :=
  (if a 0 then simpleReflection 0 else 1) *
  (if a 1 then simpleReflection 1 else 1) *
  (if a 2 then simpleReflection 2 else 1)

def normalizerWord (a : Fin 3 → Bool) (epsilon : Bool) : Mat :=
  parabolicWord a * (if epsilon then bReflection else 1)

def preservesSubsystem (A : Mat) : Prop :=
  ∀ j : Fin 6, ∃ k : Fin 6, A.mulVec (subsystemRoot j) = subsystemRoot k

instance (A : Mat) : Decidable (preservesSubsystem A) := by
  unfold preservesSubsystem
  infer_instance

theorem original_root_list :
    ∀ j : Fin 6, ∃ i : Fin 3,
      subsystemRoot j = alpha i ∨ subsystemRoot j = -(alpha i) := by
  decide

theorem original_root_reflection_formula :
    b = root 0 1 true true ∧
    (∀ (i : Fin 3) (j k : Fin 4),
      simpleReflection i j k = (if j = k then 1 else 0) - alpha i j * alpha i k) ∧
    (∀ j k : Fin 4,
      bReflection j k = (if j = k then 1 else 0) - b j * b k) := by
  constructor
  · funext k
    fin_cases k <;> norm_num [b, root, sign]
  constructor
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [simpleReflection, alpha]
  · intro j k
    fin_cases j <;> fin_cases k <;> norm_num [bReflection, b]

theorem original_reflection_coordinates :
    (∀ i : Fin 3, simpleReflection i * simpleReflection i = 1) ∧
    (∀ i j : Fin 3, simpleReflection i * simpleReflection j =
      simpleReflection j * simpleReflection i) ∧
    bReflection * bReflection = 1 ∧
    (∀ i : Fin 3, bReflection * simpleReflection i =
      simpleReflection i * bReflection) ∧
    bReflection.mulVec b = -b := by
  decide

/-- This is the exact root-string calculation used to centralize the
three actual rank-one factors; neither b+alpha nor b-alpha is a D4 root. -/
theorem original_orthogonal_root_strings :
    (∀ i : Fin 3, pairing b (alpha i) = 0) ∧
    (∀ (i : Fin 3) (j k : Fin 4), j < k → ∀ (u v : Bool),
      b + alpha i ≠ root j k u v ∧ b - alpha i ≠ root j k u v) := by
  decide

theorem original_parabolic_words :
    (∀ a : Fin 3 → Bool, preservesSubsystem (parabolicWord a) ∧
      (parabolicWord a).mulVec b = b ∧ parabolicWord a * parabolicWord a = 1) ∧
    (∀ a c : Fin 3 → Bool, ∃ d : Fin 3 → Bool,
      parabolicWord a * parabolicWord c = parabolicWord d) ∧
    Function.Injective parabolicWord := by
  decide

/-- Complete finite enumeration, checked by kernel reduction. The
arbitrary even signed permutation is retained literally. -/
theorem original_normalizer_line_certificate :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      Function.Bijective p → (∏ j, sign (s j)) = 1 →
      (preservesSubsystem (signedPermutation p s) ↔
        (signedPermutation p s).mulVec b = b ∨
        (signedPermutation p s).mulVec b = -b) := by
  decide

theorem original_normalizer_factorization_certificate :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      Function.Bijective p → (∏ j, sign (s j)) = 1 →
      preservesSubsystem (signedPermutation p s) →
      ∃ (a : Fin 3 → Bool) (epsilon : Bool),
        signedPermutation p s = normalizerWord a epsilon := by
  decide

theorem original_normalizer_words :
    (∀ (a : Fin 3 → Bool) (epsilon : Bool),
      preservesSubsystem (normalizerWord a epsilon) ∧
      ((normalizerWord a epsilon).mulVec b = b ↔ epsilon = false) ∧
      ((normalizerWord a epsilon).mulVec b = -b ↔ epsilon = true)) ∧
    (∀ (a c : Fin 3 → Bool) (epsilon delta : Bool),
      normalizerWord a epsilon = normalizerWord c delta →
      a = c ∧ epsilon = delta) := by
  decide


/-- Literal conjugation-normalization of the eight-word subgroup. Since A
is an invertible even signed permutation, the intertwining equation is
exactly A W_I A^{-1} = W_I. -/
def normalizesParabolic (A : Mat) : Prop :=
  ∀ a : Fin 3 → Bool, ∃ c : Fin 3 → Bool,
    A * parabolicWord a = parabolicWord c * A

instance (A : Mat) : Decidable (normalizesParabolic A) := by
  unfold normalizesParabolic
  infer_instance

theorem original_group_normalizer_certificate :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      Function.Bijective p → (∏ j, sign (s j)) = 1 →
      (normalizesParabolic (signedPermutation p s) ↔
        preservesSubsystem (signedPermutation p s)) := by
  decide

/-- The line-action kernel consists exactly of the original eight
simple-reflection words. The other coset is represented by s_b. -/
theorem original_kernel_words
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool)
    (hp : Function.Bijective p) (hs : (∏ j, sign (s j)) = 1)
    (hN : preservesSubsystem (signedPermutation p s)) :
    (signedPermutation p s).mulVec b = b ↔
      ∃ a : Fin 3 → Bool, signedPermutation p s = parabolicWord a := by
  obtain ⟨a, epsilon, he⟩ := original_normalizer_factorization_certificate p s hp hs hN
  rw [he]
  constructor
  · intro hb
    have hepsilon := (original_normalizer_words.1 a epsilon).2.1.mp hb
    subst epsilon
    exact ⟨a, by simp [normalizerWord]⟩
  · rintro ⟨c, hc⟩
    rw [hc]
    exact (original_parabolic_words.1 c).2.1

end Feit.EvenDOriginalA1CubeNormalizerR51
