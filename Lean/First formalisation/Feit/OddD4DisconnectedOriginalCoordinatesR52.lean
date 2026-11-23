import Feit.EvenDTrialityA2CocharactersR43
import Mathlib.Tactic.Linarith

/-! Literal coordinate calculation in the original disconnected split-D4
triality argument (current d4_triality_nonqi.tex, lines101--120).
The actual adjoint torus/root dictionary, the original component-group
injection and the reduction to this parameter remain precise separate
source/original joins. No whole centralizer classification is assumed here.
The parameter is rational and its denominator condition is intentionally
left to the actual finite-order torus dictionary: these identities hold
for every rational parameter in the displayed open interval.
-/
set_option Elab.async false
namespace Feit.OddD4DisconnectedOriginalCoordinatesR52
open scoped Matrix

abbrev Vec := Fin 4 → ℚ
def parameter (a : ℚ) : Vec := ![1/2,1/2-a,a,0]
def k (v : Vec) : Vec := ![-v 0,v 1,v 2,-v 3]
def g (v : Vec) : Vec := ![v 3,-v 2,-v 1,v 0]
def line (t : ℚ) : Vec := ![0,t,-t,0]

def AdjointLattice (v : Vec) : Prop :=
  (∃ z : Fin 4 → ℤ, ∀ i, v i=(z i : ℚ)) ∨
    (∃ z : Fin 4 → ℤ, ∀ i, v i=(z i : ℚ)+1/2)

theorem involutions_commute (v : Vec) :
    k (k v)=v ∧ g (g v)=v ∧ k (g v)=g (k v) := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [k,g]

theorem parameter_lattice_shifts (a : ℚ) :
    k (parameter a)-parameter a= ![-1,0,0,0] ∧
      g (parameter a)-parameter a= ![-1/2,-1/2,-1/2,1/2] := by
  constructor <;> ext i <;> fin_cases i <;> simp [k,g,parameter] <;> ring

theorem parameter_fixed_mod_lattice (a : ℚ) :
    AdjointLattice (k (parameter a)-parameter a) ∧
      AdjointLattice (g (parameter a)-parameter a) := by
  obtain ⟨hk,hg⟩ := parameter_lattice_shifts a
  constructor
  · rw [hk]
    left
    refine ⟨![-1,0,0,0],?_⟩
    intro i
    fin_cases i <;> norm_num
  · rw [hg]
    right
    refine ⟨![-1,-1,-1,0],?_⟩
    intro i
    fin_cases i <;> norm_num

theorem common_fixed_line (v : Vec) :
    k v=v ∧ g v=v ↔ ∃ t : ℚ, v=line t := by
  constructor
  · rintro ⟨hk,hg⟩
    have h0 : -v 0=v 0 := by simpa [k] using congrFun hk 0
    have h3 : -v 3=v 3 := by simpa [k] using congrFun hk 3
    have hv0 : v 0=0 := by linarith
    have hv3 : v 3=0 := by linarith
    have hv2 : v 2= -v 1 := by simpa [g] using (congrFun hg 2).symm
    refine ⟨v 1,?_⟩
    ext i
    fin_cases i <;> simp [line,hv0,hv3,hv2]
  · rintro ⟨t,rfl⟩
    constructor <;> ext i <;> fin_cases i <;> simp [k,g,line]

theorem parameter_root_bounds (a : ℚ) (ha : 0<a) (ha4 : a<1/4)
    (i j : Fin 4) (hij : i<j) :
    (0<parameter a i+parameter a j ∧ parameter a i+parameter a j<1) ∧
      (0<parameter a i-parameter a j ∧ parameter a i-parameter a j<1) := by
  have hval : i.val<j.val := hij
  fin_cases i <;> fin_cases j <;> norm_num at hval
  all_goals
    dsimp [parameter]
    constructor <;> constructor <;> linarith

private theorem no_integer_between (x : ℚ) (h0 : 0<x) (h1 : x<1) (z : ℤ) :
    x≠(z : ℚ) := by
  intro hz
  rw [hz] at h0 h1
  have hz0 : (0 : ℤ)<z := by exact_mod_cast h0
  have hz1 : z<(1 : ℤ) := by exact_mod_cast h1
  omega

/-- These are all roots up to negation, so no D4 root is integral at x.
The same conclusion for a negative root follows by replacing z by -z. -/
theorem parameter_roots_not_integral (a : ℚ) (ha : 0<a) (ha4 : a<1/4)
    (i j : Fin 4) (hij : i<j) (z : ℤ) :
    parameter a i+parameter a j≠(z : ℚ) ∧
      parameter a i-parameter a j≠(z : ℚ) := by
  obtain ⟨hp,hm⟩ := parameter_root_bounds a ha ha4 i j hij
  exact ⟨no_integer_between _ hp.1 hp.2 z,no_integer_between _ hm.1 hm.2 z⟩

/-- Up to negation the zero roots are e1-e4, e1+e4, e2+e3,
using the manuscript's one-based coordinates. They form A1 cubed. -/
theorem line_zero_roots (i j : Fin 4) (hij : i<j) :
    (line 1 i+line 1 j=0 ↔ (i=0 ∧ j=3) ∨ (i=1 ∧ j=2)) ∧
      (line 1 i-line 1 j=0 ↔ i=0 ∧ j=3) := by
  have hval : i.val<j.val := hij
  fin_cases i <;> fin_cases j <;> norm_num [line] at *
  all_goals decide

end Feit.OddD4DisconnectedOriginalCoordinatesR52
