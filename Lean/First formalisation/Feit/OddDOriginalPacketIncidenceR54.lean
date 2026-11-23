import Feit.OddDOriginalPairActorR54
import Mathlib.Data.Fintype.EquivFin

/-! Original EFR4/6 enriched-pair incidence. Known finite Heisenberg and
ordinary Clifford theory are not reconstructed here. Their actual original
application supplies enriched N-orbits E, the SAME constituent packet P,
multiplicity-one incidence, equivariance and the computed cardinalities.
These are INTERNAL construction obligations, not cited family outcomes.
The equal-cardinality argument derives the missing unique contributing
pair orbit and then attaches the already proved literal full-actor bridge. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalPacketIncidenceR54
open SelectorStabilizerGeometryR2 EmbeddedPairAutomorphismsR3

variable {D E P : Type} [Group D] [Fintype E] [Fintype P]
  [Nonempty E] [MulAction D E] [MulAction D P]
  (incidence : E → P → Prop)
  (hone : ∀ e, ∃! p, incidence e p)

/-- Assign the actual multiplicity-one enriched orbit to its constituent. -/
def assigned (e : E) : P := Classical.choose (hone e)

theorem assigned_mem (e : E) : incidence e (assigned incidence hone e) :=
  (Classical.choose_spec (hone e)).1

theorem assigned_eq_iff (e : E) (p : P) :
    assigned incidence hone e = p ↔ incidence e p := by
  constructor
  · intro h
    rw [← h]
    exact assigned_mem incidence hone e
  · intro hp
    exact ((Classical.choose_spec (hone e)).2 p hp).symm

variable (hequiv : ∀ (d : D) (e : E) (p : P),
    incidence e p → incidence (d • e) (d • p))
  (htrans : ∀ p q : P, ∃ d : D, d • p = q)
  (hcard : Fintype.card E = Fintype.card P)

include hequiv in
theorem assigned_equivariant (d : D) (e : E) :
    assigned incidence hone (d • e) = d • assigned incidence hone e := by
  apply (assigned_eq_iff incidence hone _ _).mpr
  exact hequiv d e _ (assigned_mem incidence hone e)

include hequiv htrans hcard in
/-- Actual equivariance and transitivity force surjectivity; the already
computed equal cardinalities then force the original incidence bijection. -/
theorem assigned_bijective : Function.Bijective (assigned incidence hone) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, hcard⟩
  intro p
  let e0 : E := Classical.choice inferInstance
  obtain ⟨d, hd⟩ := htrans (assigned incidence hone e0) p
  exact ⟨d • e0, (assigned_equivariant incidence hone hequiv d e0).trans hd⟩

variable {N X : Type} [Group N] [Finite N] [MulAction (MulAut N) X]
  (U : X → Subgroup N) (theta : ∀ x, Irr (U x)) (packet : P → Irr N)
  (represents : E → X → Prop)
  (horbit : ∀ (e : E) (x y : X), represents e x → represents e y →
    ∃ n : N, (MulAut.conj n) • x = y)
  (hcover : ∀ (p : P) (x : X),
    characterInnerProduct (theta x : U x → ℂ) (fun u => packet p u.val) ≠ 0 →
      ∃ e : E, incidence e p ∧ represents e x)

include hone hequiv htrans hcard horbit hcover in
/-- Every contributing actual pair lifts to an enriched orbit. Injectivity
of the derived association forces the same enriched orbit, hence the same
actual N-orbit. No unique-contributing-orbit conclusion is an input. -/
theorem unique_contributing_orbit (p : P) (x y : X)
    (hx : characterInnerProduct (theta x : U x → ℂ) (fun u => packet p u.val) ≠ 0)
    (hy : characterInnerProduct (theta y : U y → ℂ) (fun u => packet p u.val) ≠ 0) :
    ∃ n : N, (MulAut.conj n) • x = y := by
  obtain ⟨e, hep, hex⟩ := hcover p x hx
  obtain ⟨f, hfp, hfy⟩ := hcover p y hy
  have heq : e = f := (assigned_bijective incidence hone hequiv htrans hcard).1
    (((assigned_eq_iff incidence hone e p).mpr hep).trans
      ((assigned_eq_iff incidence hone f p).mpr hfp).symm)
  subst f
  exact horbit e x y hex hfy

include hone hequiv htrans hcard horbit hcover in
/-- The SAME packet character and geometric pair now satisfy the exact
full actor product used by the whole-projector selector. -/
theorem original_full_innerProduct
    (hmap : ∀ (a : MulAut N) (x : X) (n : N), a n ∈ U (a • x) ↔ n ∈ U x)
    (htheta : ∀ (a : MulAut N) (x : X) (u : U x),
      theta (a • x) (OddDOriginalPairActorR54.pairEquiv U hmap a x u) = theta x u)
    (p : P) (x : X)
    (hx : characterInnerProduct (theta x : U x → ℂ) (fun u => packet p u.val) ≠ 0) :
    SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms (packet p)) (lowerAutomorphisms (packet p) (U x) (theta x)) := by
  apply OddDOriginalPairActorR54.full_innerProduct U hmap theta htheta (packet p) x hx
  intro y hy
  exact unique_contributing_orbit incidence hone hequiv htrans hcard
    U theta packet represents horbit hcover p x y hx hy

end Feit.OddDOriginalPacketIncidenceR54
