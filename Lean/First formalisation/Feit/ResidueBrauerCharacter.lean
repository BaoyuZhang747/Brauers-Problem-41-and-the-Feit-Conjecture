import Feit.CompatibleResidueRootLift
import Feit.PrimeRegularEigenvalues
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Intertwining

/-!
Actual Brauer root sums using the inverse of the actual residue map.
The root-sum construction and conjugacy proof are adapted from Baoyu Zhang's
ModularRep-Lean, commit 1623a626227f65670d035dbfa1170f07554ea2a8,
packages/ModularRep/ModularRep/BrauerCharacter.lean,
SHA256 5bd959a505ef78d5c47df4a0a4155bd7b863ee079d9261917337e8954f569607.
Apache-2.0: licenses/ModularRep-APACHE-2.0.txt.
Original attribution: Lean companion to Baoyu Zhang (2026), On the inductive
blockwise Alperin weight condition for type B and type C.

Changes: values are first constructed inside the actual coefficient ring;
the lift is inverse to its residue reduction, and actual reduction of the
root sum is proved to be the modular trace. No arbitrary root equivalence,
stable-reduction character identity or independence axiom is used.
-/

noncomputable section
namespace Feit.ResidueBrauerCharacter

universe u
variable {p : ℕ} {O k K G V W : Type u}
  [CommRing O] [Field k] [Algebra O k] [Field K] [Algebra O K]
  [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The integral sum of the uniquely lifted modular eigenvalues. -/
def integralValue (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (ρ : Representation k G V) (g : PrimeRegularElement (G := G) p) : O :=
  ((ρ g.val).charpoly.roots.map r.lift).sum

/-- The characteristic-zero Brauer function with the actual residue-compatible lift. -/
def character (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (ρ : Representation k G V) : PrimeRegularElement (G := G) p → K :=
  fun g => algebraMap O K (integralValue r ρ g)

theorem reduce_integralValue [IsAlgClosed k] (hp : p.Prime)
    (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (ρ : Representation k G V) (g : PrimeRegularElement (G := G) p) :
    algebraMap O k (integralValue r ρ g) = ρ.character g.val := by
  let : NeZero (primeRegularExponent p G) := ⟨(primeRegularExponent_pos p G).ne'⟩
  unfold integralValue Representation.character
  rw [map_multiset_sum, Multiset.map_map]
  have h : (ρ g.val).charpoly.roots.map ((algebraMap O k) ∘ r.lift) =
      (ρ g.val).charpoly.roots := by
    nth_rw 2 [← Multiset.map_id (ρ g.val).charpoly.roots]
    apply Multiset.map_congr rfl
    intro a ha
    exact r.reduce_lift_of_pow_eq_one (ρ.charpolyRoot_pow_primeRegularExponent_eq_one hp g ha)
  rw [h]
  exact (Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).symm

def actionLinearEquiv (ρ : Representation k G V) (x : G) : V ≃ₗ[k] V where
  toLinearMap := ρ x
  invFun := ρ x⁻¹
  left_inv := ρ.inv_self_apply x
  right_inv := ρ.self_inv_apply x

omit [Finite G] in
theorem charpoly_conj (ρ : Representation k G V) (g x : G) :
    (ρ (x * g * x⁻¹)).charpoly = (ρ g).charpoly := by
  have hconj : ρ (x * g * x⁻¹) = (actionLinearEquiv ρ x).conj (ρ g) := by
    ext v
    simp [actionLinearEquiv, LinearEquiv.conj_apply_apply,
      ← Module.End.mul_apply, ← map_mul, mul_assoc]
  rw [hconj]
  exact LinearEquiv.charpoly_conj (actionLinearEquiv ρ x) (ρ g)

/-- The actual root-sum function is constant on conjugacy classes. -/
theorem character_conj (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    (ρ : Representation k G V) (g : PrimeRegularElement (G := G) p) (x : G) :
    character (K := K) r ρ ⟨x * g.val * x⁻¹, g.property.conj x⟩ = character r ρ g := by
  simp only [character, integralValue, charpoly_conj]

omit [Finite G] in
theorem charpoly_equiv {ρ : Representation k G V} {τ : Representation k G W}
    (e : Representation.Equiv ρ τ) (g : G) : (ρ g).charpoly = (τ g).charpoly := by
  have he : e.toLinearEquiv.conj (ρ g) = τ g := Representation.Equiv.conj_apply_self g e
  rw [← he]
  exact (LinearEquiv.charpoly_conj e.toLinearEquiv (ρ g)).symm

theorem integralValue_equiv (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    {ρ : Representation k G V} {τ : Representation k G W}
    (e : Representation.Equiv ρ τ) (g : PrimeRegularElement (G := G) p) :
    integralValue r ρ g = integralValue r τ g := by
  simp only [integralValue, charpoly_equiv e]

theorem character_equiv (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
    {ρ : Representation k G V} {τ : Representation k G W} (e : Representation.Equiv ρ τ) :
    character (K := K) r ρ = character r τ := by
  funext g
  exact congrArg (algebraMap O K) (integralValue_equiv r e g)

end Feit.ResidueBrauerCharacter
