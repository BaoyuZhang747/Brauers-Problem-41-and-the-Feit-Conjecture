import Feit.SourceScalarDeterminantBridgeR5

/-!
# Source-fixed scalar and character orbit equivalence

The literal source psi pairing intertwines forward Frobenius. Its inverse
therefore descends too, giving an actual equivalence of the finite-torus
scalar and character orbit quotients. Exact minimal periods, orbit degrees,
bounded universes and partition-valued labels are preserved.

This concerns scalar orbits inside one actual fixed torus. It does not
classify ambient semisimple classes, identify matrix characters, or supply
the manuscript parameter-selftwist join. The signed Q and source psi remain
the same throughout.
-/

noncomputable section
open scoped BigOperators
namespace Feit.SourceScalarDualOrbitsR5
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open BoundedPermutationOrbitsR3 SourceScalarDeterminantBridgeR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d)

theorem dualCharacter_symm_frobenius (ξ : Characters φ d ℂ) :
    (dualCharacter F L p ψ φ Q hφ hQ d hd).symm (characterFrobenius φ d ℂ ξ) =
      torusAutomorphism φ d ((dualCharacter F L p ψ φ Q hφ hQ d hd).symm ξ) := by
  apply (dualCharacter F L p ψ φ Q hφ hQ d hd).injective
  rw [MulEquiv.apply_symm_apply, dualCharacter_frobenius, MulEquiv.apply_symm_apply]

def inversePointOrbit (ξ : Characters φ d ℂ) : Orbits (torusAutomorphism φ d).toEquiv :=
  Quotient.mk _ ((dualCharacter F L p ψ φ Q hφ hQ d hd).symm ξ)

theorem inversePointOrbit_frobenius (ξ : Characters φ d ℂ) :
    inversePointOrbit F L p ψ φ Q hφ hQ d hd (characterFrobenius φ d ℂ ξ) =
      inversePointOrbit F L p ψ φ Q hφ hQ d hd ξ := by
  unfold inversePointOrbit
  rw [dualCharacter_symm_frobenius]
  apply Quotient.sound
  exact (show Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv
    ((dualCharacter F L p ψ φ Q hφ hQ d hd).symm ξ)
    (torusAutomorphism φ d ((dualCharacter F L p ψ φ Q hφ hQ d hd).symm ξ)) from
      ⟨1, by simp⟩).symm

def scalarOrbitInverse : DualOrbits φ d ℂ → Orbits (torusAutomorphism φ d).toEquiv :=
  Quotient.lift (inversePointOrbit F L p ψ φ Q hφ hQ d hd)
    (fun _ _ h => invariant_sameCycle (characterFrobenius φ d ℂ).toEquiv
      (inversePointOrbit F L p ψ φ Q hφ hQ d hd)
      (inversePointOrbit_frobenius F L p ψ φ Q hφ hQ d hd) h)

theorem scalarOrbitInverse_map (o : Orbits (torusAutomorphism φ d).toEquiv) :
    scalarOrbitInverse F L p ψ φ Q hφ hQ d hd
      (scalarOrbitMap F L p ψ φ Q hφ hQ d hd o) = o := by
  induction o using Quotient.inductionOn with
  | h s =>
    change Quotient.mk _ ((dualCharacter F L p ψ φ Q hφ hQ d hd).symm
      (dualCharacter F L p ψ φ Q hφ hQ d hd s)) = Quotient.mk _ s
    rw [MulEquiv.symm_apply_apply]

theorem scalarOrbitMap_inverse (o : DualOrbits φ d ℂ) :
    scalarOrbitMap F L p ψ φ Q hφ hQ d hd
      (scalarOrbitInverse F L p ψ φ Q hφ hQ d hd o) = o := by
  induction o using Quotient.inductionOn with
  | h ξ =>
    change Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ d hd
      ((dualCharacter F L p ψ φ Q hφ hQ d hd).symm ξ)) = Quotient.mk _ ξ
    rw [MulEquiv.apply_symm_apply]

/-- The actual source-fixed pairing on the orbit quotients, with a proved inverse. -/
def scalarOrbitEquiv : Orbits (torusAutomorphism φ d).toEquiv ≃ DualOrbits φ d ℂ where
  toFun := scalarOrbitMap F L p ψ φ Q hφ hQ d hd
  invFun := scalarOrbitInverse F L p ψ φ Q hφ hQ d hd
  left_inv := scalarOrbitInverse_map F L p ψ φ Q hφ hQ d hd
  right_inv := scalarOrbitMap_inverse F L p ψ φ Q hφ hQ d hd

@[simp] theorem scalarOrbitEquiv_mk (s : fixedTorus φ d) :
    scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd (Quotient.mk _ s) =
      sourceOrbit F L p ψ φ Q hφ hQ d hd s := rfl

theorem dualCharacter_iterate (k : ℕ) (s : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQ d hd ((torusAutomorphism φ d)^[k] s) =
      (characterFrobenius φ d ℂ)^[k] (dualCharacter F L p ψ φ Q hφ hQ d hd s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      dualCharacter_frobenius, ih]

theorem dualCharacter_periodic_iff (k : ℕ) (s : fixedTorus φ d) :
    IsPeriodicPt (characterFrobenius φ d ℂ) k
      (dualCharacter F L p ψ φ Q hφ hQ d hd s) ↔
      IsPeriodicPt (torusAutomorphism φ d) k s := by
  change ((characterFrobenius φ d ℂ)^[k] (dualCharacter F L p ψ φ Q hφ hQ d hd s) =
    dualCharacter F L p ψ φ Q hφ hQ d hd s) ↔ (torusAutomorphism φ d)^[k] s = s
  rw [← dualCharacter_iterate]
  exact (dualCharacter F L p ψ φ Q hφ hQ d hd).injective.eq_iff

theorem dualCharacter_minimalPeriod (s : fixedTorus φ d) :
    minimalPeriod (characterFrobenius φ d ℂ)
      (dualCharacter F L p ψ φ Q hφ hQ d hd s) =
      minimalPeriod (torusAutomorphism φ d) s := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  exact fun k => dualCharacter_periodic_iff F L p ψ φ Q hφ hQ d hd k s

theorem scalarOrbitEquiv_degree (o : Orbits (torusAutomorphism φ d).toEquiv) :
    dualDegree φ d ℂ (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o) =
      orbitDegree (torusAutomorphism φ d).toEquiv o := by
  induction o using Quotient.inductionOn with
  | h s => exact dualCharacter_minimalPeriod F L p ψ φ Q hφ hQ d hd s

def boundedOrbitEquiv (n : ℕ) :
    BoundedOrbits (torusAutomorphism φ d).toEquiv n ≃
      FiniteTorusDualLabelsR3.BoundedDualOrbits φ d ℂ n :=
  (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd).subtypeEquiv (by
    intro o
    change (0 < orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o ≤ n) ↔
      (0 < dualDegree φ d ℂ (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o) ∧
      dualDegree φ d ℂ (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o) ≤ n)
    rw [scalarOrbitEquiv_degree])

@[simp] theorem boundedOrbitEquiv_val (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o).val =
      scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o.val := rfl

theorem boundedOrbitEquiv_degree (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    FiniteTorusDualLabelsR3.degree φ d ℂ n
      (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o) =
      degree (torusAutomorphism φ d).toEquiv o :=
  scalarOrbitEquiv_degree F L p ψ φ Q hφ hQ d hd o.val

theorem scalarOrbitEquiv_mul_scalar (c : fixedTorus φ 1) (s : fixedTorus φ d) :
    scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd
      (Quotient.mk _ (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s)) =
      FiniteTorusDeterminantOrbitsR5.orbitMap φ d ℂ
        (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
        (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd (Quotient.mk _ s)) :=
  sourceOrbit_mul_scalar F L p ψ φ Q hφ hQ d hd c s

include F p ψ hφ hQ hd in
/-- Finiteness needed for weighted label sums is derived from the same source data. -/
theorem finite_fixedTorus : Finite (fixedTorus φ d) := by
  let : NeZero (Q ^ d - 1).natAbs :=
    ⟨(SourceScalarTorusConventionR4.order_pos L Q hQ d hd).ne'⟩
  exact Finite.of_injective _
    (SourceScalarTorusConventionR4.rootsEquiv L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQ d hd).injective

section Labels
variable [Finite (fixedTorus φ d)]

local instance scalarBounded_finite (n : ℕ) :
    Finite (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := by
  have : Finite (Orbits (torusAutomorphism φ d).toEquiv) := inferInstance
  exact Finite.of_injective Subtype.val Subtype.val_injective

local instance scalarBounded_fintype (n : ℕ) :
    Fintype (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := Fintype.ofFinite _

/-- Young-diagram labels on actual scalar orbits inside the fixed torus. -/
abbrev ScalarLabels (n : ℕ) :=
  {lam : BoundedOrbits (torusAutomorphism φ d).toEquiv n → YoungDiagram //
    ∑ o, degree (torusAutomorphism φ d).toEquiv o * (lam o).card = n}

def forwardLabel (n : ℕ) (lam : ScalarLabels L φ d n) :
    FiniteTorusDualLabelsR3.Labels φ d ℂ n := by
  classical
  let e := boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => FiniteTorusDualLabelsR3.degree φ d ℂ n o *
    (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, FiniteTorusDualLabelsR3.degree φ d ℂ n (e o) * (lam.val o).card =
      ∑ o, degree (torusAutomorphism φ d).toEquiv o * (lam.val o).card := by
        apply Finset.sum_congr rfl
        intro o _
        rw [boundedOrbitEquiv_degree]
    _ = n := lam.property

def backwardLabel (n : ℕ) (lam : FiniteTorusDualLabelsR3.Labels φ d ℂ n) :
    ScalarLabels L φ d n := by
  classical
  let e := boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n
  refine ⟨fun o => lam.val (e o), ?_⟩
  calc
    ∑ o, degree (torusAutomorphism φ d).toEquiv o * (lam.val (e o)).card =
      ∑ o, FiniteTorusDualLabelsR3.degree φ d ℂ n (e o) * (lam.val (e o)).card := by
        apply Finset.sum_congr rfl
        intro o _
        rw [boundedOrbitEquiv_degree]
    _ = ∑ o, FiniteTorusDualLabelsR3.degree φ d ℂ n o * (lam.val o).card :=
      Equiv.sum_comp e (fun o => FiniteTorusDualLabelsR3.degree φ d ℂ n o * (lam.val o).card)
    _ = n := lam.property

def labelsEquiv (n : ℕ) : ScalarLabels L φ d n ≃ FiniteTorusDualLabelsR3.Labels φ d ℂ n where
  toFun := forwardLabel F L p ψ φ Q hφ hQ d hd n
  invFun := backwardLabel F L p ψ φ Q hφ hQ d hd n
  left_inv lam := by
    apply Subtype.ext
    funext o
    exact congrArg lam.val (Equiv.symm_apply_apply
      (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n) o)
  right_inv lam := by
    apply Subtype.ext
    funext o
    exact congrArg lam.val (Equiv.apply_symm_apply
      (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n) o)

theorem labelsEquiv_apply (n : ℕ) (lam : ScalarLabels L φ d n)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    (labelsEquiv F L p ψ φ Q hφ hQ d hd n lam).val
      (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o) = lam.val o :=
  congrArg lam.val (Equiv.symm_apply_apply
    (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n) o)

end Labels
end Feit.SourceScalarDualOrbitsR5
