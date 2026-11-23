import Mathlib.RepresentationTheory.Irreducible
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Simple cyclic representations in arbitrary characteristic

A finite-dimensional irreducible representation of a cyclic group over an
algebraically closed field has dimension one, even when the characteristic
divides the group order. The dimension statement specializes Mathlib's theorem
for simple representations of commutative algebras. Elements of characteristic
power order then act trivially, by injectivity of Frobenius on the coefficient
field. No semisimplicity of the whole modular group algebra is used.

These are the quotient-simple-module facts in the cyclic inertia argument of
`cla:integral-extension-detector` and `exc:abelian-two-detector`. Extension of
the invariant normal-subgroup module and modular Clifford decomposition remain
separate constructions.
-/

noncomputable section
namespace Feit.ModularCyclicCharacters

variable {K G V : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : Representation K G V) [Representation.IsIrreducible ρ]

include ρ in
/-- This commutative-group fact has no condition on the characteristic
or its divisibility relation with the group order. -/
theorem finrank_eq_one_of_commutative [IsMulCommutative G] :
    Module.finrank K V = 1 :=
  Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ

include ρ in
/-- In particular, every finite-dimensional simple representation of a
finite cyclic quotient has dimension one. The result even holds without
assuming that the cyclic group is finite. -/
theorem finrank_eq_one_of_cyclic [IsCyclic G] : Module.finrank K V = 1 :=
  finrank_eq_one_of_commutative ρ

omit [IsAlgClosed K] in
/-- A characteristic-power torsion scalar in a field is the identity. -/
theorem scalar_eq_one_of_expChar_pow (p n : ℕ) [ExpChar K p]
    (c : K) (hc : c ^ (p ^ n) = 1) : c = 1 := by
  simpa only [mul_one, pow_one] using
    (ExpChar.pow_prime_pow_mul_eq_one_iff p n 1 c).mp (by simpa only [mul_one] using hc)

/-- The characteristic-primary part acts trivially on an actual irreducible
representation of a commutative group. The conclusion is an operator equality. -/
theorem apply_eq_one_of_expChar_pow [IsMulCommutative G]
    (p n : ℕ) [ExpChar K p] (g : G) (hg : g ^ (p ^ n) = 1) : ρ g = 1 := by
  have hdim := finrank_eq_one_of_commutative ρ
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact Nat.zero_lt_one)
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (ρ g)
  have hcmap : algebraMap K (Module.End K V) c = ρ g := by
    simpa only [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id] using hc.symm
  have hcpow : c ^ (p ^ n) = 1 := by
    apply (algebraMap K (Module.End K V)).injective
    rw [map_pow, hcmap, ← map_pow, hg, map_one, map_one]
  have hc1 := scalar_eq_one_of_expChar_pow p n c hcpow
  simpa only [hc1, one_smul, Module.End.one_eq_id] using hc

/-- The literal kernel contains every characteristic-primary element. -/
theorem mem_ker_of_expChar_power_order [IsMulCommutative G]
    (p : ℕ) [ExpChar K p] (g : G) (hg : ∃ n : ℕ, g ^ (p ^ n) = 1) :
    g ∈ ρ.ker := by
  obtain ⟨n, hn⟩ := hg
  exact MonoidHom.mem_ker.mpr (apply_eq_one_of_expChar_pow ρ p n g hn)

/-- Any characteristic-primary subgroup of the cyclic quotient acts
trivially. This does not require a semisimple group algebra. -/
theorem subgroup_le_ker_of_isPGroup [IsCyclic G]
    (p : ℕ) [ExpChar K p] (H : Subgroup G) (hH : IsPGroup p H) : H ≤ ρ.ker := by
  intro g hg
  obtain ⟨n, hn⟩ := hH ⟨g, hg⟩
  apply mem_ker_of_expChar_power_order ρ p g
  exact ⟨n, congrArg Subtype.val hn⟩

/-- The explicit prime-characteristic form used for the residue field. -/
theorem cyclic_char_primary_subgroup_le_ker [IsCyclic G]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup G) (hH : IsPGroup p H) : H ≤ ρ.ker :=
  subgroup_le_ker_of_isPGroup ρ p H hH

end Feit.ModularCyclicCharacters
