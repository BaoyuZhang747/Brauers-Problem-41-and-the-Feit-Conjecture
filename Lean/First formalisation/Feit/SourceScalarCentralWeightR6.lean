import Feit.FiniteDualScalarExpressionsR6
import Feit.SourceScalarDualOrbitsR5
import Feit.ScalarOrbitNormProductR5
import Feit.OrdinaryUniformTorusLabelR6

/-! The central weight of a source-fixed scalar label is the degree-one
pairing with its actual scalar product. Each orbit contributes its minimal
period norm, not the repeated norm from the common factorial level.
The same whole-unit psi, signed Frobenius, and local partition cardinalities
are retained. This is a finite pairing identity, not a character value input. -/

noncomputable section
open scoped BigOperators
namespace Feit.SourceScalarCentralWeightR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 SourceScalarDeterminantBridgeR5 SourceScalarDualOrbitsR5
open FiniteTorusNormR3 ScalarTorusNormDivisorsR3 ScalarOrbitDeterminantNormR5

section Norm
variable {L : Type*} [Field L] (φ : MulAut Lˣ) (m : ℕ)

def scalarNorm : Orbits (torusAutomorphism φ m).toEquiv → fixedTorus φ 1 :=
  Quotient.lift (fun s => pointNorm φ s.val) (fun _ _ h =>
    invariant_sameCycle (torusAutomorphism φ m).toEquiv
      (fun s => pointNorm φ s.val) (fun s => pointNorm_frobenius φ s.val) h)

@[simp] theorem scalarNorm_mk (s : fixedTorus φ m) :
    scalarNorm φ m (Quotient.mk _ s) = pointNorm φ s.val := rfl

theorem scalarNorm_out (o : Orbits (torusAutomorphism φ m).toEquiv) :
    scalarNorm φ m o = pointNorm φ o.out.val := by
  rw [← scalarNorm_mk, Quotient.out_eq]

end Norm

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQzero : (Q : L) = 0)

theorem dualCharacter_symmetric (d : ℕ) (hd : 0 < d) (s t : fixedTorus φ d) :
    dualCharacter F L p ψ φ Q hφ hQzero d hd s t =
      dualCharacter F L p ψ φ Q hφ hQzero d hd t s := by
  exact CyclicComplexPairingR3.pairing_symmetric
    (SourceScalarTorusConventionR4.generator L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQzero d hd)
    (SourceScalarTorusConventionR4.generator_generates L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQzero d hd)
    _ s t

theorem dualCharacter_norm_one (d : ℕ) (hd : 0 < d)
    (s : fixedTorus φ d) (c : fixedTorus φ 1) :
    dualCharacter F L p ψ φ Q hφ hQzero d hd s
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd _) c) =
      dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
        (normTo φ d 1 (one_dvd _) s) c := by
  rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero d hd]
  change SourceScalarTorusPairingR4.pairing L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQzero d hd _ s = _
  rw [SourceScalarTorusPairingR4.norm_compat L p
    (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQzero
    d 1 hd Nat.one_pos (one_dvd _) c]
  exact dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos c _

variable [IsAlgClosed L]
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ)

theorem orbitWeight_eq_scalarNorm (c : fixedTorus φ 1)
    (o : BoundedOrbits (torusAutomorphism φ m).toEquiv n) :
    FiniteDualScalarExpressionsR6.orbitWeight L φ Q hφ hQ m hm n c
      (boundedOrbitEquiv F L p ψ φ Q hφ hQzero m hm n o) =
      (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos (scalarNorm φ m o.val) c : ℂ) := by
  let od := boundedOrbitEquiv F L p ψ φ Q hφ hQzero m hm n o
  let r := FiniteTorusDualLabelsR3.degree φ m ℂ n od
  have hr : 0 < r := (FiniteTorusDualLabelsR3.degree_bounds φ m ℂ n od).1
  let s : fixedTorus φ m := o.val.out
  have hperiod : minimalPeriod φ s.val = r := by
    rw [← OrdinaryUniformTorusLabelR6.torus_minimalPeriod φ m s]
    change minimalPeriod (torusAutomorphism φ m).toEquiv
      (BoundedPermutationOrbitsR3.representative (torusAutomorphism φ m).toEquiv o) = r
    rw [BoundedPermutationOrbitsR3.representative_degree]
    exact (boundedOrbitEquiv_degree F L p ψ φ Q hφ hQzero m hm n o).symm
  let sr : fixedTorus φ r := ⟨s.val, by
    change IsPeriodicPt φ r s.val
    rw [← hperiod]
    exact isPeriodicPt_minimalPeriod φ s.val⟩
  have hinc : DivisorTorusPairingR4.inclusion φ r m
      (FiniteTorusDualLabelsR3.degree_dvd_level φ m ℂ n od) sr = s := Subtype.ext rfl
  have hξ : Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQzero m hm s) = od.val := by
    change scalarOrbitEquiv F L p ψ φ Q hφ hQzero m hm (Quotient.mk _ s) = _
    change scalarOrbitEquiv F L p ψ φ Q hφ hQzero m hm (Quotient.mk _ o.val.out) = _
    rw [Quotient.out_eq]
    rfl
  have hη : inflateTo φ m r (FiniteTorusDualLabelsR3.degree_dvd_level φ m ℂ n od)
      (dualCharacter F L p ψ φ Q hφ hQzero r hr sr) =
      dualCharacter F L p ψ φ Q hφ hQzero m hm s := by
    rw [← hinc]
    exact (SourceScalarTorusPairingR4.norm_compat L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ) φ Q hφ hQzero
      m r hm hr (FiniteTorusDualLabelsR3.degree_dvd_level φ m ℂ n od) sr).symm
  have hs := FiniteTorusMinimalCharacterR3.minimalCharacter_sameCycle
    L φ Q hφ hQ m hm n od _ hξ _ hη
  let cr := DivisorTorusPairingR4.inclusion φ 1 r (one_dvd _) c
  have hcr : torusAutomorphism φ r cr = cr := by
    apply Subtype.ext
    change φ c.val = c.val
    have hc : φ^[1] c.val = c.val := c.property
    simpa only [Function.iterate_one] using hc
  have heval := invariant_sameCycle (characterFrobenius φ r ℂ).toEquiv
    (fun ξ => ξ cr) (fun ξ => by change ξ (torusAutomorphism φ r cr) = ξ cr; rw [hcr]) hs
  change (FiniteTorusMinimalCharacterR3.minimalCharacter L φ Q hφ hQ m hm n od cr : ℂ) = _
  rw [heval, dualCharacter_norm_one F L p ψ φ Q hφ hQzero r hr sr c]
  congr 2
  rw [normTo_one_eq_pointNorm_pow, hperiod, Nat.div_self hr, pow_one]
  exact congrArg (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos)
    (scalarNorm_out φ m o.val).symm

section Labels
variable [Finite (fixedTorus φ m)]
local instance scalarBounded_finite : Finite (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance scalarBounded_fintype : Fintype (BoundedOrbits (torusAutomorphism φ m).toEquiv n) :=
  Fintype.ofFinite _

def weightedNorm (lam : ScalarLabels L φ m n) : fixedTorus φ 1 :=
  ∏ o, scalarNorm φ m o.val ^ (lam.val o).card

theorem centralWeight_eq_weightedNorm (c : fixedTorus φ 1) (lam : ScalarLabels L φ m n) :
    FiniteDualScalarExpressionsR6.centralWeight L φ Q hφ hQ m hm n c
      (labelsEquiv F L p ψ φ Q hφ hQzero m hm n lam) =
      (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
        (weightedNorm L φ m n lam) c : ℂ) := by
  classical
  rw [FiniteDualScalarExpressionsR6.centralWeight]
  rw [← Equiv.prod_comp (boundedOrbitEquiv F L p ψ φ Q hφ hQzero m hm n)]
  simp only [labelsEquiv_apply, orbitWeight_eq_scalarNorm]
  rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos]
  simp only [weightedNorm, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val]
  apply Finset.prod_congr rfl
  intro o _
  rw [dualCharacter_symmetric F L p ψ φ Q hφ hQzero 1 Nat.one_pos]

end Labels
end Feit.SourceScalarCentralWeightR6
