import Feit.EvenDOuterTrialityRootCertificateR44

/-! New finite coordinates for the actual order-four D4 quasi-isolated
parameter x=(1/2,0,1/4,1/4). The retained R44 signed-permutation domain
and R43 root/sign definitions are reused; no ancestor proof is replayed.
All matrices below act on columns. The two graph matrices are doubled,
so that every new finite certificate uses integers. Algebraic groups,
Frobenius/rational classes and the character argument remain separate. -/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53
open scoped Matrix BigOperators
open EvenDTrialityA2CocharactersR43 (root pairing sign)
open EvenDOuterTrialityRootCertificateR44 (signedPermutation)

abbrev Vec := Fin 4 → ℤ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def parameter4 : Vec := ![2,0,1,1]
def mu : Vec := ![0,0,1,-1]
def beta : Fin 3 → Vec := ![![1,-1,0,0], ![1,1,0,0], ![0,0,1,1]]
def centralRoot : Vec := ![-1,0,0,-1]

/-- Four times an adjoint-lattice vector has residues all zero or all two. -/
def lattice4 (v : Vec) : Prop :=
  (∀ i, v i % 4 = 0) ∨ (∀ i, v i % 4 = 2)

instance (v : Vec) : Decidable (lattice4 v) := by
  unfold lattice4
  infer_instance

def w : Fin 3 → Mat :=
  ![!![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1],
    !![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,0,-1; 0,0,-1,0]]

def reflectionMu : Mat := !![1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,1,0]
def v0 : Mat := w 0 * w 1
def v1 : Mat := w 0 * w 2
def inverter : Mat := w 0 * w 1 * w 2
def component (a b c : Bool) : Mat :=
  (if a then reflectionMu else 1) * (if b then v0 else 1) *
    (if c then v1 else 1)

theorem reflections_and_commutation :
    (∀ i, w i * w i = 1) ∧
    (∀ i j, w i * w j = w j * w i) ∧
    reflectionMu * reflectionMu = 1 ∧
    (∀ i, reflectionMu * w i = w i * reflectionMu) := by
  decide

/-- Each displayed w is the reflection in its actual beta root. -/
theorem reflection_entries :
    ∀ i r c, w i r c = (if r = c then 1 else 0) - beta i r * beta i c := by
  intro i r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> norm_num [w, beta]

theorem reflection_mu_entries :
    ∀ r c, reflectionMu r c = (if r = c then 1 else 0) - mu r * mu c := by
  intro r c
  fin_cases r <;> fin_cases c <;> norm_num [reflectionMu, mu]

theorem actual_integral_roots :
    ∀ (i j : Fin 4) (s t : Bool), i < j →
      (pairing (root i j s t) parameter4 % 4 = 0 ↔
        i = 2 ∧ j = 3 ∧ s ≠ t) := by
  decide

theorem component_parameter_shifts :
    v0.mulVec parameter4 - parameter4 = ![-4,0,0,0] ∧
    v1.mulVec parameter4 - parameter4 = ![-2,2,-2,-2] ∧
    (v0 * v1).mulVec parameter4 - parameter4 = ![-2,-2,-2,-2] := by
  decide

theorem component_parameter_fixed :
    ∀ a b c, lattice4 ((component a b c).mulVec parameter4 - parameter4) := by
  decide

/-- This enumerates the original complete 192-element D4 Weyl domain.
The eight matrices are a derived stabilizer, not a supplied hypothesis. -/
theorem full_parameter_stabilizer :
    ∀ (p : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      Function.Bijective p → (∏ j, sign (s j)) = 1 →
      (lattice4 ((signedPermutation p s).mulVec parameter4 - parameter4) ↔
        ∃ a b c : Bool, signedPermutation p s = component a b c) := by
  decide

theorem eight_distinct_components :
    ∀ a b c d e f,
      component a b c = component d e f ↔ a = d ∧ b = e ∧ c = f := by
  decide

theorem component_mu_action :
    ∀ a b c, (component a b c).mulVec mu = if a then -mu else mu := by
  decide

theorem inverter_identities :
    inverter = -reflectionMu ∧ inverter * inverter = 1 ∧
    inverter.mulVec parameter4 = -parameter4 ∧ inverter.mulVec mu = mu := by
  decide

/-- Twice the graph cycle on beta0,beta1,beta2, fixing centralRoot. -/
def graphCycle2 : Mat :=
  !![1,-1,1,1; 1,-1,-1,-1; 1,1,1,-1; 1,1,-1,1]

/-- Twice the graph transposition exchanging beta1,beta2. -/
def graphSwap2 : Mat :=
  !![1,-1,1,1; -1,1,1,1; 1,1,1,-1; 1,1,-1,1]

def cycleIndex : Fin 3 → Fin 3 := ![1,2,0]
def swapIndex : Fin 3 → Fin 3 := ![0,2,1]

theorem graph_frame :
    (∀ i, graphCycle2.mulVec (beta i) = 2 • beta (cycleIndex i)) ∧
    (∀ i, graphSwap2.mulVec (beta i) = 2 • beta (swapIndex i)) ∧
    graphCycle2.mulVec centralRoot = 2 • centralRoot ∧
    graphSwap2.mulVec centralRoot = 2 • centralRoot := by
  decide

theorem graph_relations_and_fixed_vectors :
    graphCycle2 * graphCycle2 * graphCycle2 = 8 • (1 : Mat) ∧
    graphSwap2 * graphSwap2 = 4 • (1 : Mat) ∧
    graphSwap2 * graphCycle2 * graphSwap2 = 2 • (graphCycle2 * graphCycle2) ∧
    graphCycle2.mulVec parameter4 = 2 • parameter4 ∧
    graphSwap2.mulVec parameter4 = 2 • parameter4 ∧
    graphCycle2.mulVec mu = 2 • mu ∧ graphSwap2.mulVec mu = 2 • mu := by
  decide

theorem graph_reflection_transport :
    (∀ i, graphCycle2 * w i = w (cycleIndex i) * graphCycle2) ∧
    (∀ i, graphSwap2 * w i = w (swapIndex i) * graphSwap2) ∧
    graphCycle2 * inverter = inverter * graphCycle2 ∧
    graphSwap2 * inverter = inverter * graphSwap2 := by
  decide

end Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53
