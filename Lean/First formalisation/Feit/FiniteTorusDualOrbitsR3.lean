import Feit.FiniteTorusCharacterFourierR3
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Genuine finite dual-character Frobenius orbits and descent of the exact
weighted Fourier polynomial. Characters are actual homomorphisms from the
fixed torus to coefficient units. Their finiteness over a domain follows
from roots of unity, and their Frobenius periods divide the torus exponent.
No scalar-side/dual-side identification or norm-direct-limit comparison is
assumed. The action convention is forward pullback xi composed with F.

Background: Thiem--Vinroot (2007), Section2, printed710/PDF4, and Section4.1
Eq.(4.4), printed715/PDF9. This finite-level construction is a proved
dependency for, not a replacement of, their norm-compatible dual system. -/

noncomputable section
namespace Feit.FiniteTorusDualOrbitsR3
open Function FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3

section General
variable {G : Type*} [Group G] (a : MulAut G) (R : Type*) [CommRing R]

/-- Actual forward pullback on the finite-torus character group. -/
def characterAutomorphism : MulAut (G →* Rˣ) where
  toFun ξ := ξ.comp a.toMonoidHom
  invFun ξ := ξ.comp a.symm.toMonoidHom
  left_inv ξ := by ext x; simp
  right_inv ξ := by ext x; simp
  map_mul' ξ ψ := by ext x; rfl

@[simp] theorem characterAutomorphism_apply (ξ : G →* Rˣ) (x : G) :
    characterAutomorphism a R ξ x = ξ (a x) := rfl

theorem characterAutomorphism_iterate (m : ℕ) (ξ : G →* Rˣ) (x : G) :
    ((characterAutomorphism a R)^[m] ξ) x = ξ (a^[m] x) := by
  induction m generalizing ξ with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, characterAutomorphism_apply,
      Function.iterate_succ_apply']

end General

/-- A function invariant under a permutation is constant on its actual
SameCycle classes, including inverse iterates. -/
theorem invariant_sameCycle {X A : Type*} (f : Equiv.Perm X) (v : X → A)
    (hv : ∀ x, v (f x) = v x) {x y : X} (hxy : Equiv.Perm.SameCycle f x y) :
    v x = v y := by
  obtain ⟨z,rfl⟩ := hxy
  symm
  apply zpow_induction_left (g := f) (P := fun g : Equiv.Perm X => v (g x) = v x)
  · rfl
  · intro g hg
    exact (hv (g x)).trans hg
  · intro g hg
    exact (hv (f⁻¹ (g x))).symm.trans (by simpa using hg)

variable {T : Type*} [Group T] (φ : MulAut T) (r : ℕ)
  (R : Type*) [CommRing R]

abbrev Characters := fixedTorus φ r →* Rˣ

def characterFrobenius : MulAut (Characters φ r R) :=
  characterAutomorphism (torusAutomorphism φ r) R

@[simp] theorem characterFrobenius_apply (ξ : Characters φ r R) (x : fixedTorus φ r) :
    characterFrobenius φ r R ξ x = ξ (torusAutomorphism φ r x) := rfl

theorem torusAutomorphism_iterate_val (m : ℕ) (x : fixedTorus φ r) :
    ((torusAutomorphism φ r)^[m] x).val = φ^[m] x.val := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, torusAutomorphism_val,
      Function.iterate_succ_apply]

theorem torusAutomorphism_periodic (x : fixedTorus φ r) :
    IsPeriodicPt (torusAutomorphism φ r) r x := by
  apply Subtype.ext
  exact (torusAutomorphism_iterate_val φ r r x).trans x.property

theorem characterFrobenius_periodic (ξ : Characters φ r R) :
    IsPeriodicPt (characterFrobenius φ r R) r ξ := by
  apply MonoidHom.ext
  intro x
  change ((characterAutomorphism (torusAutomorphism φ r) R)^[r] ξ) x = ξ x
  rw [characterAutomorphism_iterate]
  exact congrArg ξ (torusAutomorphism_periodic φ r x)

/-- The actual quotient of actual torus characters by Frobenius iteration. -/
abbrev DualOrbits := Orbits (characterFrobenius φ r R).toEquiv

instance dualOrbits_finite [Finite (fixedTorus φ r)] [IsDomain R] :
    Finite (DualOrbits φ r R) := by
  have : Finite (Characters φ r R) := inferInstance
  infer_instance

instance dualOrbits_fintype [Finite (fixedTorus φ r)] [IsDomain R] :
    Fintype (DualOrbits φ r R) := Fintype.ofFinite _

def dualDegree (o : DualOrbits φ r R) : ℕ :=
  orbitDegree (characterFrobenius φ r R).toEquiv o

theorem dualDegree_pos (hr : 0 < r) (o : DualOrbits φ r R) :
    0 < dualDegree φ r R o := by
  induction o using Quotient.inductionOn with
  | h ξ => exact (characterFrobenius_periodic φ r R ξ).minimalPeriod_pos hr

theorem dualDegree_dvd (o : DualOrbits φ r R) : dualDegree φ r R o ∣ r := by
  induction o using Quotient.inductionOn with
  | h ξ => exact (characterFrobenius_periodic φ r R ξ).minimalPeriod_dvd

variable (n : ℕ) (hr : 0 < r) (hrn : r ≤ n) [Fintype (fixedTorus φ r)]

theorem fourierPower_sameCycle {ξ ψ : Characters φ r R}
    (hξψ : Equiv.Perm.SameCycle (characterFrobenius φ r R).toEquiv ξ ψ) :
    fourierPower φ n r hr hrn ξ = fourierPower φ n r hr hrn ψ :=
  invariant_sameCycle (characterFrobenius φ r R).toEquiv
    (fourierPower φ n r hr hrn)
    (fun ξ => fourierPower_pullback φ n r hr hrn ξ) hξψ

/-- Choice-free Fourier polynomial on the genuine finite dual orbit.
Well-definedness is proved from actual Frobenius pullback invariance. -/
def orbitFourier (o : DualOrbits φ r R) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  Quotient.lift (fourierPower φ n r hr hrn)
    (fun _ _ h => fourierPower_sameCycle φ r R n hr hrn h) o

@[simp] theorem orbitFourier_mk (ξ : Characters φ r R) :
    orbitFourier φ r R n hr hrn (Quotient.mk _ ξ) =
      fourierPower φ n r hr hrn ξ := rfl

end Feit.FiniteTorusDualOrbitsR3
