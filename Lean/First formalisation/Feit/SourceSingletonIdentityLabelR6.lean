import Feit.SourceSingletonScalarTwistR6
import Feit.TrivialDualGreenPolynomialR6

/-! The literal identity singleton under the fixed source pairing is the
genuine trivial-character dual orbit. This identifies the actual k=1
staircase label with the constructed single-support Green label. -/

noncomputable section
namespace Feit.SourceSingletonIdentityLabelR6
open SourceSingletonScalarTwistR6 TrivialDualGreenLabelR6
open SourceScalarDualOrbitsR5 SourceScalarDeterminantBridgeR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open BoundedPermutationOrbitsR3 OrdinaryUniformTorusLabelR6
open StaircaseYoungDiagramsR2
open OrdinaryUniformRootCosetR6 PartitionJordanStringsR3
open FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x, φ x=x^Q) (hQ : (Q:L)=0)

section Orbit
variable (d : ℕ) (hd : 0<d) [Finite (fixedTorus φ d)]

theorem orbit_trivial_iff (n : ℕ) (hn : 0<n)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n)
    (x : fixedTorus φ d) (hx : Quotient.mk _ x=o.val) :
    boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o = trivialOrbit φ d ℂ n hn ↔
      x.val=1 := by
  constructor
  · intro he
    have hq := congrArg Subtype.val he
    rw [boundedOrbitEquiv_val, ← hx, scalarOrbitEquiv_mk] at hq
    change Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ d hd x) =
      Quotient.mk _ (1 : Characters φ d ℂ) at hq
    have hc := (Quotient.exact hq).eq_of_right
      (show Function.IsFixedPt (characterFrobenius φ d ℂ).toEquiv 1 from
        map_one (characterFrobenius φ d ℂ))
    have hxe : x=1 := (dualCharacter F L p ψ φ Q hφ hQ d hd).injective
      (hc.trans (map_one _).symm)
    exact congrArg Subtype.val hxe
  · intro he
    have hxe : x=1 := Subtype.ext he
    apply Subtype.ext
    rw [boundedOrbitEquiv_val, ← hx, hxe, scalarOrbitEquiv_mk]
    change Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ d hd 1) =
      Quotient.mk _ (1 : Characters φ d ℂ)
    rw [map_one]

end Orbit

def staircasePartition (a : ℕ) : PartitionOf (rank 1 a) :=
  ⟨staircase a, by simp only [rank, one_mul]⟩

theorem identity_label (a : ℕ) (ha : 0<a)
    [Finite (fixedTorus φ (rank 1 a).factorial)] :
    labelsEquiv F L p ψ φ Q hφ hQ (rank 1 a).factorial (Nat.factorial_pos _)
      (rank 1 a) (labels φ 1 1 (identity_stable φ) a F p ψ (by simp) ha) =
    singleLabel φ (rank 1 a).factorial ℂ (rank 1 a) (rank_pos ha)
      (staircase a) (by simp only [rank, one_mul]) := by
  classical
  apply Subtype.ext
  funext o
  obtain ⟨s, rfl⟩ := (boundedOrbitEquiv F L p ψ φ Q hφ hQ
    (rank 1 a).factorial (Nat.factorial_pos _) (rank 1 a)).surjective o
  obtain ⟨x,hx⟩ := Quotient.exists_rep s.val
  rw [labelsEquiv_apply, labels_apply φ 1 1 (identity_stable φ) a F p ψ (by simp) ha s x hx,
    singleLabel_apply]
  have he := orbit_trivial_iff F L p ψ φ Q hφ hQ
    (rank 1 a).factorial (Nat.factorial_pos _) (rank 1 a) (rank_pos ha) s x hx
  rw [mem_coset_one, ← he]

variable [IsAlgClosed L]

theorem linear_identity_label (a : ℕ) (ha : 0<a) :
    OrdinaryUniformActualLabelsR6.linearDualLabel F L p ψ 1 (by simp) 1 a ha
      (identity_stable (scalarFrobenius F L)) =
    TrivialDualGreenPolynomialR6.linearLabel F L (rank 1 a) (rank_pos ha)
      (staircasePartition a) :=
  identity_label F L p ψ (scalarFrobenius F L) (Nat.card F)
    (linear_power F L) (linear_cast_zero F L) a ha

theorem unitary_identity_label (a : ℕ) (ha : 0<a) :
    OrdinaryUniformActualLabelsR6.unitaryDualLabel F L p ψ 1 (by simp) 1 a ha
      (identity_stable (inverseFrobenius F L)) =
    TrivialDualGreenPolynomialR6.unitaryLabel F L (rank 1 a) (rank_pos ha)
      (staircasePartition a) :=
  identity_label F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) a ha

end Feit.SourceSingletonIdentityLabelR6
