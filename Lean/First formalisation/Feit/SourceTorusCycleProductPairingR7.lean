import Feit.FinitePermutationCycleProductR7
import Feit.SourcePermutationCyclePairingR7

/-! Product of the actual SAME-psi cycle pairings equals the full intrinsic
lattice monomial. Minimal periods, cycle torus points, the common root and
lattice coefficients are constructed. No universal toral evaluation input
or ambient DL-column comparison is used. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.SourceTorusCycleProductPairingR7
open BoundedPermutationOrbitsR3 SourcePermutationCyclePairingR7
open SourceTorusExponentCoordinatesR7

variable (I : Type*) [Fintype I] (v : Equiv.Perm I) (Q : ℤ)
  (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

local instance orbitFintype : Fintype (Orbits v) := Fintype.ofFinite _

theorem pairing_product (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)
    (s : I → rootsOfUnity h L) (hs : ∀ i, (s (v i)).val ^ Q = (s i).val)
    (t : I → Lˣ) (ht : ∀ i, t (v i) = t i ^ Q) :
    (∏ o : Orbits v, SourceScalarTorusPairingR4.pairing L p
      (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
      φ Q hφ hQ (Function.minimalPeriod v o.out)
      (FinitePermutationCycleProductR7.minimalPeriod_pos I v o)
      (dualPoint I v Q L φ hφ (fun j => (s j).val) hs
        (Function.minimalPeriod v o.out) o.out (Function.iterate_minimalPeriod))
      (primalPoint I v Q L φ hφ t ht
        (Function.minimalPeriod v o.out) o.out (Function.iterate_minimalPeriod))) =
      (ψ (∏ i, t i ^ latticeCoefficient F L p ψ h hh hp I v Q s i)).val := by
  simp_rw [pairing_cycle I v Q F L p ψ φ hφ hQ h hh hp s hs t ht]
  let χ : Lˣ →* ℂˣ :=
    (PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp ψ.toMonoidHom
  change (∏ o : Orbits v, χ (∏ j ∈ Finset.range (Function.minimalPeriod v o.out),
    t (v^[j] o.out) ^ latticeCoefficient F L p ψ h hh hp I v Q s (v^[j] o.out))) =
      χ (∏ i, t i ^ latticeCoefficient F L p ψ h hh hp I v Q s i)
  rw [← map_prod]
  exact congrArg χ (FinitePermutationCycleProductR7.prod_cycles I v Lˣ
    (fun i => t i ^ latticeCoefficient F L p ψ h hh hp I v Q s i))

end Feit.SourceTorusCycleProductPairingR7
