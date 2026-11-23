import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

/-! Exact four-point triality calculation used in the two original split-D4
nonquasiisolated propositions.  The dictionary identifies the actual centre
or its character group with C2 squared and a selected nonidentity triality
orientation with the displayed map.  The generic coordinate transport
retains the actual torsor points; it assumes no fixed extension or diagonal
complement. Nilpotent Sylow commutation, the actual outer-group embedding,
and existence of ordinary character extensions remain separate inputs.
-/
set_option Elab.async false
namespace Feit.OddD4OriginalTrialityAffineR53

abbrev Bits := Bool × Bool
def zero : Bits := (false,false)
def add (x y : Bits) : Bits := (Bool.xor x.1 y.1,Bool.xor x.2 y.2)
def tau (x : Bits) : Bits := (x.2,Bool.xor x.1 x.2)
def action (reverse : Bool) (x : Bits) : Bits :=
  if reverse then tau (tau x) else tau x
def affine (a : Bits) (reverse : Bool) (x : Bits) : Bits := add a (action reverse x)

theorem triality_order_and_fixed :
    ∀ reverse : Bool, (∀ x, action reverse (action reverse (action reverse x))=x) ∧
      (∀ x, action reverse x=x ↔ x=zero) := by
  decide

theorem nonzero_orbit (reverse : Bool) (x y : Bits) (hx : x≠zero) (hy : y≠zero) :
    y=x ∨ y=action reverse x ∨ y=action reverse (action reverse x) := by
  revert reverse x y
  decide

/-- Any triality-stable subset containing zero and one nonzero point is
the whole actual four-point group after the coordinate identification. -/
theorem invariant_nontrivial_exhaustive (reverse : Bool) (P : Bits → Prop)
    (hzero : P zero) (hstable : ∀ x, P x → P (action reverse x))
    (hne : ∃ x, P x ∧ x≠zero) : ∀ y, P y := by
  obtain ⟨x,hx,hx0⟩ := hne
  intro y
  by_cases hy : y=zero
  · simpa only [hy] using hzero
  · rcases nonzero_orbit reverse x y hx0 hy with rfl | rfl | rfl
    · exact hx
    · exact hstable x hx
    · exact hstable _ (hstable x hx)

/-- Invertible 1-triality on C2 squared: every literal affine translate
has exactly one fixed point, for either orientation of the graph cycle. -/
theorem unique_affine_fixed (a : Bits) (reverse : Bool) :
    ∃! x : Bits, affine a reverse x=x := by
  revert a reverse
  unfold ExistsUnique
  decide

/-- e is a coordinate bijection obtained by choosing one origin in the
actual torsor. The resulting point is still an element of that torsor. -/
theorem actual_unique_affine_fixed {X : Type*} (e : X ≃ Bits)
    (f : X → X) (a : Bits) (reverse : Bool)
    (he : ∀ x, e (f x)=affine a reverse (e x)) : ∃! x : X, f x=x := by
  obtain ⟨x,hx,hu⟩ := unique_affine_fixed a reverse
  refine ⟨e.symm x,?_,?_⟩
  · apply e.injective
    simpa only [he,e.apply_symm_apply] using hx
  · intro y hy
    apply e.injective
    rw [e.apply_symm_apply]
    apply hu (e y)
    rw [← he,hy]

/-- Every actual commuting automorphism, including coefficient actions,
fixes the same selected point. This does not assume its fixedness. -/
theorem commuting_map_fixes {X : Type*} (f : X → X)
    (hunique : ∃! x : X, f x=x) (x : X) (hx : f x=x)
    (u : X → X) (hu : Function.Commute f u) : u x=x := by
  obtain ⟨z,hz,hzunique⟩ := hunique
  have hux : f (u x)=u x := by rw [hu x,hx]
  exact (hzunique (u x) hux).trans (hzunique x hx).symm

end Feit.OddD4OriginalTrialityAffineR53
