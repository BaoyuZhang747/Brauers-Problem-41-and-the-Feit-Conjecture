import Feit.SourceScalarDualOrbitsR5
import Feit.FiniteTorusDeterminantLabelsR5

/-! Literal multiplication of scalar parameters induces inverse pullback
on their actual Young-diagram labels. The source-fixed orbit equivalence
intertwines this action with the genuine degree-one norm character action.
Partition values are retained exactly; no transpose or ambient class map
is inserted. -/

noncomputable section
open scoped BigOperators
namespace Feit.SourceScalarLabelActionR5
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open SourceScalarDeterminantBridgeR5 SourceScalarDualOrbitsR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d)

include F p ψ hφ hQ hd in
theorem scalar_mul_sameCycle (c : fixedTorus φ 1) {s t : fixedTorus φ d}
    (hst : Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv s t) :
    Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s)
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * t) := by
  apply Quotient.exact (s := Equiv.Perm.SameCycle.setoid (torusAutomorphism φ d).toEquiv)
  apply (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd).injective
  rw [scalarOrbitEquiv_mul_scalar, scalarOrbitEquiv_mul_scalar]
  exact congrArg (fun o => FiniteTorusDeterminantOrbitsR5.orbitMap φ d ℂ
    (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
    (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o)) (Quotient.sound hst)

/-- The quotient map is literally induced by c*s on the actual torus. -/
def scalarOrbitAction (c : fixedTorus φ 1) :
    Orbits (torusAutomorphism φ d).toEquiv → Orbits (torusAutomorphism φ d).toEquiv :=
  Quotient.map (fun s => DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s)
    (fun _ _ h => scalar_mul_sameCycle F L p ψ φ Q hφ hQ d hd c h)

@[simp] theorem scalarOrbitAction_mk (c : fixedTorus φ 1) (s : fixedTorus φ d) :
    scalarOrbitAction F L p ψ φ Q hφ hQ d hd c (Quotient.mk _ s) =
      Quotient.mk _ (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c * s) := rfl

theorem orbitEquiv_scalar (c : fixedTorus φ 1)
    (o : Orbits (torusAutomorphism φ d).toEquiv) :
    scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd
      (scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o) =
    FiniteTorusDeterminantOrbitsR5.orbitMap φ d ℂ
      (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
      (scalarOrbitEquiv F L p ψ φ Q hφ hQ d hd o) := by
  induction o using Quotient.inductionOn with
  | h s => exact scalarOrbitEquiv_mul_scalar F L p ψ φ Q hφ hQ d hd c s

theorem scalarOrbitAction_degree (c : fixedTorus φ 1)
    (o : Orbits (torusAutomorphism φ d).toEquiv) :
    orbitDegree (torusAutomorphism φ d).toEquiv
      (scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o) =
      orbitDegree (torusAutomorphism φ d).toEquiv o := by
  rw [← scalarOrbitEquiv_degree F L p ψ φ Q hφ hQ d hd,
    orbitEquiv_scalar, FiniteTorusDeterminantOrbitsR5.orbitMap_degree,
    scalarOrbitEquiv_degree]

def scalarOrbitPermutation (c : fixedTorus φ 1) :
    Equiv.Perm (Orbits (torusAutomorphism φ d).toEquiv) where
  toFun := scalarOrbitAction F L p ψ φ Q hφ hQ d hd c
  invFun := scalarOrbitAction F L p ψ φ Q hφ hQ d hd c⁻¹
  left_inv o := by
    induction o using Quotient.inductionOn with
    | h s => simp only [scalarOrbitAction_mk, map_inv, inv_mul_cancel_left]
  right_inv o := by
    induction o using Quotient.inductionOn with
    | h s => simp only [scalarOrbitAction_mk, map_inv, mul_inv_cancel_left]

def boundedScalarPermutation (n : ℕ) (c : fixedTorus φ 1) :
    Equiv.Perm (BoundedOrbits (torusAutomorphism φ d).toEquiv n) :=
  (scalarOrbitPermutation F L p ψ φ Q hφ hQ d hd c).subtypeEquiv (by
    intro o
    change (0 < orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o ≤ n) ↔
      (0 < orbitDegree (torusAutomorphism φ d).toEquiv
        (scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o) ∧
      orbitDegree (torusAutomorphism φ d).toEquiv
        (scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o) ≤ n)
    rw [scalarOrbitAction_degree])

theorem boundedScalarPermutation_degree (n : ℕ) (c : fixedTorus φ 1)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    degree (torusAutomorphism φ d).toEquiv
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c o) =
      degree (torusAutomorphism φ d).toEquiv o :=
  scalarOrbitAction_degree F L p ψ φ Q hφ hQ d hd c o.val

theorem boundedOrbitEquiv_scalar (n : ℕ) (c : fixedTorus φ 1)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c o) =
    FiniteTorusDeterminantOrbitsR5.boundedEquiv φ d ℂ n
      (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
      (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o) := by
  apply Subtype.ext
  exact orbitEquiv_scalar F L p ψ φ Q hφ hQ d hd c o.val

section Labels
variable [Finite (fixedTorus φ d)]

local instance scalarBounded_finite (n : ℕ) :
    Finite (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := by
  have : Finite (Orbits (torusAutomorphism φ d).toEquiv) := inferInstance
  exact Finite.of_injective Subtype.val Subtype.val_injective

local instance scalarBounded_fintype (n : ℕ) :
    Fintype (BoundedOrbits (torusAutomorphism φ d).toEquiv n) :=
  Fintype.ofFinite _

/-- Inverse pullback of actual scalar Young-diagram values by c*s. -/
def scalarLabelAction (n : ℕ) (c : fixedTorus φ 1) (lam : ScalarLabels L φ d n) :
    ScalarLabels L φ d n := by
  classical
  let e := boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => degree (torusAutomorphism φ d).toEquiv o *
    (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree (torusAutomorphism φ d).toEquiv (e o) * (lam.val o).card =
        ∑ o, degree (torusAutomorphism φ d).toEquiv o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedScalarPermutation_degree]
    _ = n := lam.property

theorem scalarLabelAction_apply (n : ℕ) (c : fixedTorus φ 1)
    (lam : ScalarLabels L φ d n) (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    (scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam).val
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c o) = lam.val o :=
  congrArg lam.val (Equiv.symm_apply_apply
    (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c) o)

theorem labelsEquiv_scalar (n : ℕ) (c : fixedTorus φ 1) (lam : ScalarLabels L φ d n) :
    labelsEquiv F L p ψ φ Q hφ hQ d hd n
      (scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam) =
    FiniteTorusDeterminantLabelsR5.labelsEquiv φ d ℂ n
      (dualCharacter F L p ψ φ Q hφ hQ 1 Nat.one_pos c)
      (labelsEquiv F L p ψ φ Q hφ hQ d hd n lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨a, rfl⟩ := ((boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c).trans
    (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n)).surjective o
  change (labelsEquiv F L p ψ φ Q hφ hQ d hd n
    (scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam)).val
    (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n
      (boundedScalarPermutation F L p ψ φ Q hφ hQ d hd n c a)) = _
  simp only [Equiv.trans_apply]
  rw [labelsEquiv_apply, scalarLabelAction_apply, boundedOrbitEquiv_scalar,
    FiniteTorusDeterminantLabelsR5.labelsEquiv_apply, labelsEquiv_apply]

end Labels
end Feit.SourceScalarLabelActionR5
