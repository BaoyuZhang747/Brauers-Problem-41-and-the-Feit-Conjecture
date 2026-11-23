import Feit.ResidueBrauerCharacter
import Feit.CharpolyExact
import Feit.GroupAlgebraRepresentation
import Feit.RestrictionMultiplicity

/-! The actual residue-compatible root sums are additive on exact sequences
of group-algebra modules. This follows from proved characteristic-polynomial
factorization; no Brauer additivity or Jordan–Hoelder identity is assumed. -/

noncomputable section
namespace Feit.ResidueBrauerCharacter

universe u
variable {p : ℕ} {O k G M N P : Type u} [CommRing O] [Field k] [Algebra O k]
  [Group G] [Finite G]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module (MonoidAlgebra k G) N]
  [IsScalarTower k (MonoidAlgebra k G) N] [FiniteDimensional k N]
  [AddCommGroup P] [Module k P] [Module (MonoidAlgebra k G) P]
  [IsScalarTower k (MonoidAlgebra k G) P] [FiniteDimensional k P]

def moduleIntegral (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (M : Type u) [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M] [FiniteDimensional k M] :
    PrimeRegularElement (G := G) p → O :=
  integralValue r (GroupAlgebraRepresentation.representation (K := k) (G := G) (M := M))

def moduleRepresentationEquiv (e : M ≃ₗ[MonoidAlgebra k G] N) :
    Representation.Equiv
      (GroupAlgebraRepresentation.representation (K := k) (G := G) (M := M))
      (GroupAlgebraRepresentation.representation (K := k) (G := G) (M := N)) where
  __ := e.restrictScalars k
  isIntertwining' g := by
    ext m
    exact e.map_smul (MonoidAlgebra.single g (1 : k)) m

theorem moduleIntegral_equiv (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (e : M ≃ₗ[MonoidAlgebra k G] N) : moduleIntegral r M = moduleIntegral r N := by
  funext g
  exact integralValue_equiv r (moduleRepresentationEquiv e) g

theorem moduleIntegral_exact (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (f : N →ₗ[MonoidAlgebra k G] M) (q : M →ₗ[MonoidAlgebra k G] P)
    (hf : Function.Injective f) (hq : Function.Surjective q) (hexact : Function.Exact f q) :
    moduleIntegral r M = moduleIntegral r N + moduleIntegral r P := by
  funext g
  let ρ := GroupAlgebraRepresentation.representation (K := k) (G := G) (M := M)
  let τ := GroupAlgebraRepresentation.representation (K := k) (G := G) (M := N)
  let σ := GroupAlgebraRepresentation.representation (K := k) (G := G) (M := P)
  have hchar : (ρ g.val).charpoly = (τ g.val).charpoly * (σ g.val).charpoly :=
    charpoly_eq_mul_of_exact (f.restrictScalars k) (q.restrictScalars k) hf hq hexact
      (τ g.val) (ρ g.val) (σ g.val)
      (fun x => f.map_smul (MonoidAlgebra.single g.val (1 : k)) x)
      (fun x => q.map_smul (MonoidAlgebra.single g.val (1 : k)) x)
  change ((ρ g.val).charpoly.roots.map r.lift).sum =
    ((τ g.val).charpoly.roots.map r.lift).sum + ((σ g.val).charpoly.roots.map r.lift).sum
  rw [hchar, Polynomial.roots_mul]
  · simp
  · exact mul_ne_zero (τ g.val).charpoly_monic.ne_zero (σ g.val).charpoly_monic.ne_zero

theorem moduleIntegral_subsingleton [Subsingleton M]
    (r : CompatibleResidueRootLift O k (primeRegularExponent p G)) : moduleIntegral r M = 0 := by
  funext g
  let ρ := GroupAlgebraRepresentation.representation (K := k) (G := G) (M := M)
  have hz : ρ g.val = 0 := Subsingleton.elim _ _
  change ((ρ g.val).charpoly.roots.map r.lift).sum = 0
  rw [hz, LinearMap.charpoly_zero]
  simp [Module.finrank_zero_of_subsingleton]

end Feit.ResidueBrauerCharacter
