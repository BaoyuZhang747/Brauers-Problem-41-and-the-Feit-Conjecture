import Feit.SimpleClassAutomorphismWeights
import Feit.CyclicRestrictionCoefficient
import Feit.PrimeIntegralPermutationDetector

/-! Actual group automorphisms act on the finite simple classes above an
invariant normal constituent. The cyclic restriction formula then supplies
a fixed class with coefficient prime to p, without a supplied class action
or a supplied coefficient-sum formula. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation
open scoped BigOperators

universe u
variable {K G V M P : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [Group P]
  (N : Subgroup G) (ρ : Representation K N V)

set_option backward.isDefEq.respectTransparency false in
theorem isAbove_automorphism (φ : MulAut G) (ψ : MulAut N)
    (hcompat : ∀ n : N, φ.symm (n : G) = (ψ.symm n : G))
    (e : Equiv (pull ψ ρ) ρ) (c : Class K G) (hc : IsAbove N ρ c) :
    IsAbove N ρ (automorphism φ c) := by
  obtain ⟨f, hf⟩ := hc
  let E := automorphismEquiv φ c
  let g : IntertwiningMap ρ ((representation K G (automorphism φ c)).comp N.subtype) :=
    { toLinearMap := E.symm.toLinearMap.comp (f.toLinearMap.comp e.symm.toLinearMap)
      isIntertwining' n := by
        ext v
        change E.symm (f (e.symm (ρ n v))) =
          representation K G (automorphism φ c) n (E.symm (f (e.symm v)))
        have he : e.symm (ρ n v) = ρ (ψ.symm n) (e.symm v) :=
          Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap n v
        rw [he]
        change E.symm (f (ρ (ψ.symm n) (e.symm v))) = _
        rw [f.isIntertwining]
        change E.symm (representation K G c (ψ.symm n : G) (f (e.symm v))) = _
        rw [← hcompat n]
        exact Representation.IntertwiningMap.isIntertwining _ _ E.symm.toIntertwiningMap
          (n : G) (f (e.symm v)) }
  refine ⟨g, fun hz => hf ?_⟩
  ext v
  apply E.symm.injective
  have hv := DFunLike.congr_fun hz (e v)
  change E.symm (f (e.symm (e v))) = 0 at hv
  simpa using hv

variable (φ : P →* MulAut G) (ψ : P →* MulAut N)
  (hcompat : ∀ (p : P) (n : N), (φ p).symm (n : G) = ((ψ p).symm n : G))
  (eρ : ∀ p : P, Equiv (pull (ψ p) ρ) ρ)

def aboveAutomorphism (p : P) (c : Above N ρ) : Above N ρ :=
  ⟨automorphism (φ p) c.val,
    isAbove_automorphism N ρ (φ p) (ψ p) (hcompat p) (eρ p) c.val c.property⟩

abbrev aboveAutomorphismAction : MulAction P (Above N ρ) where
  smul := aboveAutomorphism N ρ φ ψ hcompat eρ
  one_smul c := by
    apply Subtype.ext
    change automorphism (φ 1) c.val = c.val
    rw [map_one, automorphism_one]
  mul_smul p q c := by
    apply Subtype.ext
    change automorphism (φ (p * q)) c.val =
      automorphism (φ p) (automorphism (φ q) c.val)
    rw [map_mul, automorphism_mul]

variable [IsAlgClosed K] [N.Normal] [IsCyclic (G ⧸ N)] [IsIrreducible ρ]

include ψ hcompat eρ in
/-- Passing through the cyclic overgroup preserves the existence of a fixed
constituent with coefficient nonzero modulo the chosen prime. -/
theorem exists_fixed_above_coefficient {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) (τ : Representation K G M)
    (eτ : ∀ g : P, Equiv (pull (φ g) τ) τ)
    (hn : ¬ p ∣ ModularCoefficientHom.coefficient N ρ τ) :
    ∃ c : Above N ρ,
      (∀ g : P, automorphism (φ g) c.val = c.val) ∧
      ¬ p ∣ compositionWeight τ c.val := by
  let := aboveAutomorphismAction N ρ φ ψ hcompat eρ
  have hinv : ∀ (g : P) (c : Above N ρ),
      (compositionWeight τ (g • c).val : ZMod p) = (compositionWeight τ c.val : ZMod p) := by
    intro g c
    exact congrArg (Nat.cast : ℕ → ZMod p)
      (compositionWeight_invariant_of_pull_equiv (φ g) τ (eτ g) c.val)
  have hsum : ∑ c : Above N ρ, (compositionWeight τ c.val : ZMod p) ≠ 0 := by
    rw [← Nat.cast_sum, ← cyclic_coefficient_eq_sum_above N ρ τ]
    exact fun h => hn ((ZMod.natCast_eq_zero_iff _ p).mp h)
  obtain ⟨c, hc, hw⟩ := PrimeIntegralPermutationDetector.exists_fixed_nonzero_weight hP
    (fun c : Above N ρ => (compositionWeight τ c.val : ZMod p)) hinv hsum
  refine ⟨c, fun g => congrArg Subtype.val (hc g), ?_⟩
  exact fun hd => hw ((ZMod.natCast_eq_zero_iff _ p).mpr hd)

end Feit.SimpleRepresentationClasses
