import Feit.EvenDOuterTrialityRootCertificateR44
import Mathlib.Tactic.Ring

/-! The literal A2 subsystem used in the original unipotent-triality proof.
This checks the manuscript's own root and coroot-span calculation, using
the already certified D4 triality matrix. The established subsystem-group
and root-datum theorems, and the actual original group identification, are
separate precise application inputs; no Chevalley group theory is rebuilt. -/
set_option Elab.async false
namespace Feit.TrialityOriginalFixedA2CoordinatesR55
open scoped Matrix BigOperators
open EvenDTrialityA2CocharactersR43 (root pairing)
open EvenDOuterTrialityRootCertificateR44 (Vec gammaNumerator)

def a : Vec := ![0,1,-1,0]
def b : Vec := ![1,0,1,0]
def subsystemRoot : Fin 6 → Vec := ![a,b,a+b,-a,-b,-(a+b)]

theorem original_cartan :
    pairing a a = 2 ∧ pairing b b = 2 ∧ pairing a b = -1 := by
  decide

theorem original_fixed (j : Fin 6) :
    gammaNumerator.mulVec (subsystemRoot j) = 2 • subsystemRoot j := by
  revert j
  decide

theorem original_plane (j : Fin 6) :
    subsystemRoot j 3 = 0 ∧
      subsystemRoot j 2 = subsystemRoot j 0 - subsystemRoot j 1 := by
  revert j
  decide

theorem original_root_intersection
    (i j : Fin 4) (hij : i < j) (u v : Bool) :
    (∃ l : Fin 6, root i j u v = subsystemRoot l) ↔
      root i j u v 3 = 0 ∧ root i j u v 2 = root i j u v 0 - root i j u v 1 := by
  revert i j u v
  decide

theorem original_closed
    (x y : Fin 6) (i j : Fin 4) (hij : i < j) (u v : Bool)
    (he : subsystemRoot x + subsystemRoot y = root i j u v) :
    ∃ l : Fin 6, root i j u v = subsystemRoot l := by
  apply (original_root_intersection i j hij u v).mpr
  obtain ⟨hx0,hx⟩ := original_plane x
  obtain ⟨hy0,hy⟩ := original_plane y
  rw [← he]
  constructor
  · simp only [Pi.add_apply, hx0, hy0, add_zero]
  · simp only [Pi.add_apply, hx, hy]
    ring

def rationalPlane (x y : ℚ) : Fin 4 → ℚ := ![y,x,y-x,0]

theorem original_coroot_span (x y : ℚ) :
    rationalPlane x y = x • (fun i => (a i : ℚ)) + y • (fun i => (b i : ℚ)) := by
  ext i
  fin_cases i <;> simp [rationalPlane, a, b] <;> ring

/-- Literal coordinate dictionary for the simply connected D4 coroot lattice. -/
def inD4CorootLattice (v : Fin 4 → ℚ) : Prop :=
  ∃ z : Vec, v = (fun i => (z i : ℚ)) ∧ Even (∑ i, z i)

/-- The actual A2 coroot span has no extra integral D4 lattice points. -/
theorem original_saturated (x y : ℚ) :
    inD4CorootLattice (rationalPlane x y) ↔
      ∃ m n : ℤ, x = (m : ℚ) ∧ y = (n : ℚ) := by
  constructor
  · rintro ⟨z, hz, _⟩
    refine ⟨z 1, z 0, ?_, ?_⟩
    · simpa [rationalPlane] using congrFun hz 1
    · simpa [rationalPlane] using congrFun hz 0
  · rintro ⟨m,n,rfl,rfl⟩
    refine ⟨![n,m,n-m,0], ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [rationalPlane]
    · refine ⟨n, ?_⟩
      simp [Fin.sum_univ_succ] <;> ring

/-- The adjoint D4 coweight-lattice dictionary: integral pairing with every root.
Its identification with the actual group's cocharacter lattice is a cited
root-datum application, not an additional coordinate hypothesis. -/
def inD4CoweightLattice (v : Fin 4 → ℚ) : Prop :=
  ∀ i j : Fin 4, i < j → ∀ u w : Bool,
    ∃ n : ℤ, ∑ k, (root i j u w k : ℚ) * v k = (n : ℚ)

/-- The same subsystem is saturated even in the adjoint coweight lattice. -/
theorem original_adjoint_saturated (x y : ℚ) :
    inD4CoweightLattice (rationalPlane x y) ↔
      ∃ m n : ℤ, x = (m : ℚ) ∧ y = (n : ℚ) := by
  constructor
  · intro hv
    obtain ⟨m, hm⟩ := hv 1 3 (by decide) true true
    obtain ⟨n, hn⟩ := hv 0 3 (by decide) true true
    refine ⟨m,n,?_,?_⟩
    · simpa [rationalPlane, root, EvenDTrialityA2CocharactersR43.sign,
        Fin.sum_univ_succ] using hm
    · simpa [rationalPlane, root, EvenDTrialityA2CocharactersR43.sign,
        Fin.sum_univ_succ] using hn
  · rintro ⟨m,n,rfl,rfl⟩ i j hij u w
    have hz : rationalPlane (m : ℚ) (n : ℚ) =
        fun k => ((![n,m,n-m,0] : Vec) k : ℚ) := by
      ext k
      fin_cases k <;> simp [rationalPlane]
    refine ⟨∑ k, root i j u w k * (![n,m,n-m,0] : Vec) k, ?_⟩
    rw [hz]
    simp only [Int.cast_sum, Int.cast_mul]

end Feit.TrialityOriginalFixedA2CoordinatesR55
