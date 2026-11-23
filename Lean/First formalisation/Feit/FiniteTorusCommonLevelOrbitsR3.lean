import Feit.FiniteDualOrbitPowersR3

/-! Genuine bounded dual orbits are independent of a sufficiently divisible
positive common torus level. The map is actual norm inflation. Injectivity
comes from norm surjectivity, and surjectivity is constructed by actual
fixed-character descent. No bijection of label sets is assumed. -/

noncomputable section
namespace Feit.FiniteTorusCommonLevelOrbitsR3
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusDivisorOrbitsR3
open ScalarTorusNormDivisorsR3 FiniteTorusMinimalCharacterR3

section General
variable {T : Type*} [CommGroup T] (φ : MulAut T) (m M : ℕ) (hdiv : m ∣ M)
  (R : Type*) [CommRing R]

def inflateOrbit : DualOrbits φ m R → DualOrbits φ M R :=
  Quotient.map (inflateTo φ M m hdiv) (by
    rintro ξ ψ ⟨z,hz⟩
    exact ⟨z, (inflateTo_zpow φ M m hdiv R z ξ).symm.trans
      (congrArg (inflateTo φ M m hdiv) hz)⟩)

@[simp] theorem inflateOrbit_mk (ξ : Characters φ m R) :
    inflateOrbit φ m M hdiv R (Quotient.mk _ ξ) =
      Quotient.mk _ (inflateTo φ M m hdiv ξ) := rfl

theorem inflateOrbit_injective (hnorm : Function.Surjective (normTo φ M m hdiv)) :
    Function.Injective (inflateOrbit φ m M hdiv R) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h ξ =>
    induction b using Quotient.inductionOn with
    | h ψ =>
      intro he
      exact Quotient.sound
        ((inflateTo_sameCycle_iff φ M m hdiv R hnorm ξ ψ).mp (Quotient.exact he))

theorem inflateOrbit_degree (hnorm : Function.Surjective (normTo φ M m hdiv))
    (o : DualOrbits φ m R) :
    dualDegree φ M R (inflateOrbit φ m M hdiv R o) = dualDegree φ m R o := by
  induction o using Quotient.inductionOn with
  | h ξ => exact (inflateTo_minimalPeriod φ M m hdiv R hnorm ξ).symm

variable (hnorm : Function.Surjective (normTo φ M m hdiv)) (n : ℕ)

def boundedInflate (o : BoundedDualOrbits φ m R n) : BoundedDualOrbits φ M R n :=
  ⟨inflateOrbit φ m M hdiv R o.val, by
    change 0 < dualDegree φ M R (inflateOrbit φ m M hdiv R o.val) ∧
      dualDegree φ M R (inflateOrbit φ m M hdiv R o.val) ≤ n
    rw [inflateOrbit_degree φ m M hdiv R hnorm]
    exact o.property⟩

@[simp] theorem boundedInflate_val (o : BoundedDualOrbits φ m R n) :
    (boundedInflate φ m M hdiv R hnorm n o).val = inflateOrbit φ m M hdiv R o.val := rfl

theorem boundedInflate_degree (o : BoundedDualOrbits φ m R n) :
    FiniteTorusDualLabelsR3.degree φ M R n (boundedInflate φ m M hdiv R hnorm n o) =
      FiniteTorusDualLabelsR3.degree φ m R n o :=
  inflateOrbit_degree φ m M hdiv R hnorm o.val

theorem boundedInflate_injective :
    Function.Injective (boundedInflate φ m M hdiv R hnorm n) := by
  intro a b he
  apply Subtype.ext
  exact inflateOrbit_injective φ m M hdiv R hnorm (congrArg Subtype.val he)

end General

section Scalar
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m M n : ℕ) (hm : 0 < m) (hM : 0 < M) (hdiv : m ∣ M)
  (hcover : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ m)

include hcover in
theorem boundedInflate_surjective :
    Function.Surjective (boundedInflate φ m M hdiv ℂ
      (normTo_surjective_of_power L φ Q hφ M m hM hm hdiv (hQ m hm).2) n) := by
  intro o
  have hfix : (representative φ M n o).comp
      (torusAutomorphism φ M ^ m).toMonoidHom = representative φ M n o := by
    apply character_fixed_of_periodic φ M m ℂ
    apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
    rw [representative_degree]
    exact hcover _ (degree_bounds φ M ℂ n o).1 (degree_bounds φ M ℂ n o).2
  obtain ⟨ξ,hξ,_⟩ := existsUnique_inflateTo_of_fixed_of_power L φ Q hφ M m hM hm
    hdiv (hQ m hm).1 (hQ m hm).2 (representative φ M n o) hfix
  have hdeg : minimalPeriod (characterFrobenius φ m ℂ) ξ =
      FiniteTorusDualLabelsR3.degree φ M ℂ n o := by
    rw [inflateTo_minimalPeriod φ M m hdiv ℂ
      (normTo_surjective_of_power L φ Q hφ M m hM hm hdiv (hQ m hm).2), hξ]
    exact representative_degree φ M n o
  refine ⟨⟨Quotient.mk _ ξ, ?_⟩, ?_⟩
  · change 0 < minimalPeriod (characterFrobenius φ m ℂ) ξ ∧
      minimalPeriod (characterFrobenius φ m ℂ) ξ ≤ n
    rw [hdeg]
    exact degree_bounds φ M ℂ n o
  · apply Subtype.ext
    change Quotient.mk _ (inflateTo φ M m hdiv ξ) = o.val
    rw [hξ]
    exact representative_orbit φ M n o

/-- Actual norm inflation is an equivalence on the bounded dual universe. -/
def boundedEquiv : BoundedDualOrbits φ m ℂ n ≃ BoundedDualOrbits φ M ℂ n :=
  Equiv.ofBijective
    (boundedInflate φ m M hdiv ℂ
      (normTo_surjective_of_power L φ Q hφ M m hM hm hdiv (hQ m hm).2) n)
    ⟨boundedInflate_injective _ _ _ _ _ _ _,
      boundedInflate_surjective L φ Q hφ hQ m M n hm hM hdiv hcover⟩

@[simp] theorem boundedEquiv_val (o : BoundedDualOrbits φ m ℂ n) :
    (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o).val =
      inflateOrbit φ m M hdiv ℂ o.val := rfl

theorem boundedEquiv_degree (o : BoundedDualOrbits φ m ℂ n) :
    FiniteTorusDualLabelsR3.degree φ M ℂ n
        (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o) =
      FiniteTorusDualLabelsR3.degree φ m ℂ n o :=
  boundedInflate_degree φ m M hdiv ℂ
    (normTo_surjective_of_power L φ Q hφ M m hM hm hdiv (hQ m hm).2) n o

end Scalar

section Concrete
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3 FiniteDualOrbitPowersR3
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n M : ℕ) (hM : 0 < M) (hdiv : commonLevel n ∣ M)

def linearEquiv : LinearDualOrbits F L n ≃ BoundedDualOrbits (scalarFrobenius F L) M ℂ n :=
  boundedEquiv L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn)

def unitaryEquiv : UnitaryDualOrbits F L n ≃ BoundedDualOrbits (inverseFrobenius F L) M ℂ n :=
  boundedEquiv L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn)

theorem linearEquiv_degree (o : LinearDualOrbits F L n) :
    FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) M ℂ n
        (linearEquiv F L n M hM hdiv o) =
      FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o :=
  boundedEquiv_degree _ _ _ _ _ _ _ _ _ _ _ _ o

theorem unitaryEquiv_degree (o : UnitaryDualOrbits F L n) :
    FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) M ℂ n
        (unitaryEquiv F L n M hM hdiv o) =
      FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o :=
  boundedEquiv_degree _ _ _ _ _ _ _ _ _ _ _ _ o

end Concrete
end Feit.FiniteTorusCommonLevelOrbitsR3
