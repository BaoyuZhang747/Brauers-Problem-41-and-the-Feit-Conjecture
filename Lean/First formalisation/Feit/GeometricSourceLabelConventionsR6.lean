import Feit.ActualSourceScalarLabelsR5
import Feit.FiniteDualGreenMatrixValuesR4

/-! Exact convention checks for the source-fixed scalar/dual label map.
The same psi preserves every local partition and orbit degree. In
particular a componentwise self-transpose source label is sent to a
componentwise self-transpose genuine dual label. On this subclass the
public Weyl convention and the direct Schur convention give the same
constructed polynomial. The unitary positive-character sign is also
rewritten explicitly on the same source scalar orbits.

These are algebraic statements about existing constructions. This module
adds no published input and makes no assertion about cohomology or the
geometric meaning of the canonical actual Irr. A proposed source semantic
identification through SFV (2019), Section 2B/Remark 2.2, must be reviewed
separately before it is used to name a manuscript rho. The qualification
to self-transpose labels avoids relying on an unstated conversion between
the different partition conventions of the references. -/

noncomputable section
open scoped BigOperators
namespace Feit.GeometricSourceLabelConventionsR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

theorem linear_dual_transpose_eq_iff (lam : LinearScalarLabels F L n) :
    transposeLinearLabel F L n (linearLabelsEquiv F L p ψ n lam) =
        linearLabelsEquiv F L p ψ n lam ↔
      ∀ o, (lam.val o).transpose = lam.val o := by
  constructor
  · intro he o
    have hv := congrArg (fun a : LinearLabels F L n =>
      a.val (linearOrbitEquiv F L p ψ n o)) he
    simpa only [transposeLinearLabel, linearLabelsEquiv_apply] using hv
  · intro hself
    apply Subtype.ext
    funext o
    obtain ⟨s, rfl⟩ := (linearOrbitEquiv F L p ψ n).surjective o
    simpa only [transposeLinearLabel, linearLabelsEquiv_apply] using hself s

theorem unitary_dual_transpose_eq_iff (lam : UnitaryScalarLabels F L n) :
    transposeUnitaryLabel F L n (unitaryLabelsEquiv F L p ψ n lam) =
        unitaryLabelsEquiv F L p ψ n lam ↔
      ∀ o, (lam.val o).transpose = lam.val o := by
  constructor
  · intro he o
    have hv := congrArg (fun a : UnitaryLabels F L n =>
      a.val (unitaryOrbitEquiv F L p ψ n o)) he
    simpa only [transposeUnitaryLabel, unitaryLabelsEquiv_apply] using hv
  · intro hself
    apply Subtype.ext
    funext o
    obtain ⟨s, rfl⟩ := (unitaryOrbitEquiv F L p ψ n).surjective o
    simpa only [transposeUnitaryLabel, unitaryLabelsEquiv_apply] using hself s

variable [IsAlgClosed L]

theorem linear_expression_of_selfTranspose (lam : LinearScalarLabels F L n)
    (hself : ∀ o, (lam.val o).transpose = lam.val o) :
    linearExpression F L n (linearLabelsEquiv F L p ψ n lam) =
      linearSchurProduct F L n (linearLabelsEquiv F L p ψ n lam) := by
  rw [linearExpression_eq_direct,
    (linear_dual_transpose_eq_iff F L p ψ n lam).mpr hself]

theorem unitary_expression_of_selfTranspose (lam : UnitaryScalarLabels F L n)
    (hself : ∀ o, (lam.val o).transpose = lam.val o) :
    unitaryExpression F L n (unitaryLabelsEquiv F L p ψ n lam) =
      directUnitaryExpression F L n (unitaryLabelsEquiv F L p ψ n lam) := by
  rw [unitaryExpression_eq_direct,
    (unitary_dual_transpose_eq_iff F L p ψ n lam).mpr hself]

local instance : Finite (UnitaryScalarOrbits F L n) := by
  have : Finite (BoundedPermutationOrbitsR3.Orbits
      (torusAutomorphism (inverseFrobenius F L) (commonLevel n)).toEquiv) :=
    inferInstance
  exact Finite.of_injective
    (fun o : UnitaryScalarOrbits F L n => o.val) Subtype.val_injective

local instance : Fintype (UnitaryScalarOrbits F L n) := Fintype.ofFinite _

/-- The actual GU sign, with the identical pairing and local partitions,
written on the source scalar orbits rather than the dual orbit quotient. -/
theorem unitary_signExponent_source (lam : UnitaryScalarLabels F L n) :
    unitarySignExponent F L n (unitaryLabelsEquiv F L p ψ n lam) =
      n / 2 + ∑ o : UnitaryScalarOrbits F L n,
        BoundedPermutationOrbitsR3.degree
          (torusAutomorphism (inverseFrobenius F L) (commonLevel n)).toEquiv o *
          FiniteGreenAlphabetR3.partitionStatistic (lam.val o).transpose := by
  unfold unitarySignExponent
  congr 1
  rw [← Equiv.sum_comp (unitaryOrbitEquiv F L p ψ n)]
  simp only [unitaryOrbitEquiv_degree, unitaryLabelsEquiv_apply]

theorem unitary_signExponent_source_of_selfTranspose (lam : UnitaryScalarLabels F L n)
    (hself : ∀ o, (lam.val o).transpose = lam.val o) :
    unitarySignExponent F L n (unitaryLabelsEquiv F L p ψ n lam) =
      n / 2 + ∑ o : UnitaryScalarOrbits F L n,
        BoundedPermutationOrbitsR3.degree
          (torusAutomorphism (inverseFrobenius F L) (commonLevel n)).toEquiv o *
          FiniteGreenAlphabetR3.partitionStatistic (lam.val o) := by
  rw [unitary_signExponent_source]
  simp only [hself]

end Feit.GeometricSourceLabelConventionsR6
