import Feit.OrdinaryUniformActualLabelsR6

/-! The literal uniform source labels are componentwise self-transpose.
This discharges the partition-convention premise for the separate same-psi
geometric correspondence consumer: every component is the actual staircase
or the empty diagram. It does not assume or identify a geometric character,
and it does not suppress the separately retained unitary cycle/sign factor. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryUniformSelfTransposeR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 StaircaseYoungDiagramsR2
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3

theorem orbitLabel_selfTranspose {L : Type*} [Field L] (φ : MulAut Lˣ)
    (k : ℕ) [NeZero k] (lam : Lˣ) (hstable : Stable φ k lam) (a d : ℕ)
    (o : Orbits (torusAutomorphism φ d).toEquiv) :
    (orbitLabel φ k lam hstable a d o).transpose = orbitLabel φ k lam hstable a d o := by
  have hb : (⊥ : YoungDiagram).transpose = ⊥ := by
    apply SetLike.ext
    intro x
    simp
  simp only [orbitLabel_out]
  split_ifs
  · exact staircase_transpose a
  · exact hb

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

theorem linearScalarLabel_selfTranspose
    (hstable : Stable (scalarFrobenius F L) k lam) (o : LinearScalarOrbits F L (rank k a)) :
    ((linearScalarLabel F L p ψ k hkp lam a ha hstable).val o).transpose =
      (linearScalarLabel F L p ψ k hkp lam a ha hstable).val o :=
  orbitLabel_selfTranspose (scalarFrobenius F L) k lam hstable a (rank k a).factorial o.val

theorem unitaryScalarLabel_selfTranspose
    (hstable : Stable (inverseFrobenius F L) k lam) (o : UnitaryScalarOrbits F L (rank k a)) :
    ((unitaryScalarLabel F L p ψ k hkp lam a ha hstable).val o).transpose =
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable).val o :=
  orbitLabel_selfTranspose (inverseFrobenius F L) k lam hstable a (rank k a).factorial o.val

end Feit.OrdinaryUniformSelfTransposeR6
