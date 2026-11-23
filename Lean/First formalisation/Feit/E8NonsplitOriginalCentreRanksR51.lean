import Feit.E8NonsplitOriginalRootCoordinatesR51
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact rational centre and fixed-space computation on the SAME original
Bourbaki coordinates and longest E7 matrix. Geometric interpretation as
connected-centre dimension and split rank remains the precise root-datum/
torus theorem application. No group-theoretic rank conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalCentreRanksR51
open E8NonsplitOriginalRootCoordinatesR51

abbrev QVec := Fin 8 → ℚ
def simpleQ (i : Fin 8) : QVec := fun k => (simpleTwice i k : ℚ)
def centreQ : QVec := fun k => (centreLine k : ℚ)
def bQ : QVec := fun k => (b k : ℚ)
def cQ : QVec := fun k => (c k : ℚ)
def longestQ : Matrix (Fin 8) (Fin 8) ℚ := fun i j => (longest i j : ℚ)
def plane (u v : ℚ) : QVec := ![0,0,0,0,0,u,v,u+v]
def rootsSix : Matrix (Fin 6) (Fin 8) ℚ :=
  ![simpleQ 0,simpleQ 1,simpleQ 2,simpleQ 3,simpleQ 4,simpleQ 5]
def leviCentre : Submodule ℚ QVec := LinearMap.ker (Matrix.toLin' rootsSix)
def fixedCentre : Submodule ℚ QVec :=
  leviCentre ⊓ LinearMap.ker (Matrix.toLin' longestQ - LinearMap.id)
def standardCentre : Submodule ℚ QVec :=
  leviCentre ⊓ LinearMap.ker (dotProductBilin ℚ ℚ (simpleQ 6))
def ambientCentre : Submodule ℚ QVec :=
  (leviCentre ⊓ LinearMap.ker (dotProductBilin ℚ ℚ bQ)) ⊓
    LinearMap.ker (dotProductBilin ℚ ℚ cQ)

theorem original_levi_centre_plane (x : QVec) :
    x ∈ leviCentre ↔ ∃ u v : ℚ, x = plane u v := by
  change rootsSix.mulVec x = 0 ↔ _
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    dsimp [rootsSix, simpleQ, simpleTwice, Matrix.mulVec] at h0 h1 h2 h3 h4 h5
    norm_num [dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
    change x 0 + (-x 1 + (-x 2 + (-x 3 + (-x 4 + (-x 5 + (-x 6 + x 7)))))) = 0 at h0
    change -(2 * x 2) + 2 * x 3 = 0 at h4
    change -(2 * x 3) + 2 * x 4 = 0 at h5
    refine ⟨x 5, x 6, ?_⟩
    funext i
    fin_cases i
    · change x 0 = 0; linarith
    · change x 1 = 0; linarith
    · change x 2 = 0; linarith
    · change x 3 = 0; linarith
    · change x 4 = 0; linarith
    · change x 5 = x 5; rfl
    · change x 6 = x 6; rfl
    · change x 7 = x 5 + x 6; linarith
  · rintro ⟨u,v,rfl⟩
    funext i
    fin_cases i <;> dsimp [rootsSix, simpleQ, simpleTwice, plane, Matrix.mulVec] <;>
      norm_num [dotProduct, Fin.sum_univ_succ] <;> ring

theorem original_longest_on_centre (u v : ℚ) :
    longestQ.mulVec (plane u v) = plane (-u) (u+v) := by
  funext i
  fin_cases i <;> norm_num [longestQ, longest, plane, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ] <;> ring

theorem original_extra_root_pairings (u v : ℚ) :
    dotProduct (simpleQ 6) (plane u v) = 2*u ∧
    dotProduct bQ (plane u v) = v-u ∧
    dotProduct cQ (plane u v) = 2*u+v := by
  refine ⟨?_, ?_, ?_⟩
  · change dotProduct (![0,0,0,0,-2,2,0,0] : QVec) (plane u v) = 2*u
    norm_num [plane, dotProduct, Fin.sum_univ_succ] <;> ring
  · change dotProduct (![0,0,0,0,0,-1,1,0] : QVec) (plane u v) = v-u
    norm_num [plane, dotProduct, Fin.sum_univ_succ] <;> ring
  · change dotProduct (![0,0,0,0,0,1,0,1] : QVec) (plane u v) = 2*u+v
    norm_num [plane, dotProduct, Fin.sum_univ_succ] <;> ring

theorem plane_zero_eq_smul (v : ℚ) : plane 0 v = v • centreQ := by
  funext i
  fin_cases i <;> norm_num [plane, centreQ, centreLine]

theorem centreQ_ne_zero : centreQ ≠ 0 := by
  intro h
  have he := congrFun h 6
  change (1 : ℚ) = 0 at he
  norm_num at he

theorem original_fixed_centre_eq_line :
    fixedCentre = Submodule.span ℚ {centreQ} := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,v,rfl⟩ := (original_levi_centre_plane x).mp hx.1
    have hfix := hx.2
    change longestQ.mulVec (plane u v) - plane u v = 0 at hfix
    have he := congrFun (sub_eq_zero.mp hfix) 5
    rw [original_longest_on_centre] at he
    change -u = u at he
    have hu : u = 0 := by linarith
    rw [hu]
    exact Submodule.mem_span_singleton.mpr ⟨v, (plane_zero_eq_smul v).symm⟩
  · intro hx
    obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [← plane_zero_eq_smul]
    constructor
    · exact (original_levi_centre_plane _).mpr ⟨0,v,rfl⟩
    · change longestQ.mulVec (plane 0 v) - plane 0 v = 0
      rw [original_longest_on_centre]
      simp

theorem original_standard_centre_eq_line :
    standardCentre = Submodule.span ℚ {centreQ} := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,v,rfl⟩ := (original_levi_centre_plane x).mp hx.1
    have he : dotProduct (simpleQ 6) (plane u v) = 0 := hx.2
    rw [(original_extra_root_pairings u v).1] at he
    have hu : u = 0 := by linarith
    rw [hu]
    exact Submodule.mem_span_singleton.mpr ⟨v, (plane_zero_eq_smul v).symm⟩
  · intro hx
    obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [← plane_zero_eq_smul]
    constructor
    · exact (original_levi_centre_plane _).mpr ⟨0,v,rfl⟩
    · change dotProduct (simpleQ 6) (plane 0 v) = 0
      rw [(original_extra_root_pairings 0 v).1]
      ring

theorem original_fixed_and_standard_rank_one :
    Module.finrank ℚ fixedCentre = 1 ∧ Module.finrank ℚ standardCentre = 1 := by
  rw [original_fixed_centre_eq_line, original_standard_centre_eq_line]
  exact ⟨finrank_span_singleton centreQ_ne_zero, finrank_span_singleton centreQ_ne_zero⟩

theorem original_ambient_centre_eq_bot : ambientCentre = ⊥ := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u,v,rfl⟩ := (original_levi_centre_plane x).mp hx.1.1
    have hb : dotProduct bQ (plane u v) = 0 := hx.1.2
    have hc : dotProduct cQ (plane u v) = 0 := hx.2
    rw [(original_extra_root_pairings u v).2.1] at hb
    rw [(original_extra_root_pairings u v).2.2] at hc
    have hu : u = 0 := by linarith
    have hv : v = 0 := by linarith
    rw [Submodule.mem_bot]
    funext i
    fin_cases i <;> norm_num [plane, hu, hv]
  · exact bot_le

theorem original_ambient_rank_zero : Module.finrank ℚ ambientCentre = 0 := by
  rw [original_ambient_centre_eq_bot]
  simp

end Feit.E8NonsplitOriginalCentreRanksR51
