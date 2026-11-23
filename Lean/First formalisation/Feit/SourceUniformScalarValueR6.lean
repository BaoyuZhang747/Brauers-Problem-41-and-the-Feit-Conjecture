import Feit.SourceUniformCentralWeightR6

/-! The normalized a=1 source scalar value. The normalization of psi(lambda)
is the explicit choice at uniform_staircases.tex line34. Actual coset products
are transported through the same whole-unit psi; in particular no assertion
psi(-1)=-1 is made in characteristic two. The signed degree-one lattice
pairing gives the exponent epsilon*C, and existing arithmetic separates its
rational sign and primitive power. No value of beta is assumed here. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformScalarValueR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open SourceUniformEigenvalueProductR6 SourceUniformCentralWeightR6
open SourceScalarDeterminantBridgeR5 SourceFiniteFieldConventionR5
open ScalarRootJoinCongruenceR3 FiniteTorusCharacterFourierR3 StaircaseYoungDiagramsR2

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : Convention L p) (k : ℕ) [NeZero k] (hkp : k.Coprime p)

local instance : Fintype (rootsOfUnity k L) := Fintype.ofFinite _
local instance : Fintype (rootsOfUnity k ℂ) := Fintype.ofFinite _
local instance (lam : Lˣ) : Fintype (coset k lam) := Fintype.ofFinite _
local instance (lam : ℂˣ) : Fintype (coset k lam) := Fintype.ofFinite _

include F hkp in
theorem psi_eigenvalueProduct (lam : Lˣ) :
    (ψ (eigenvalueProduct k lam)).val = eigenvalueProduct k (ψ lam).val := by
  let f : Lˣ →* ℂˣ := (PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp ψ.toMonoidHom
  have hp : eigenvalueProduct k lam = ∏ z : rootsOfUnity k L, lam * z.val := by
    unfold eigenvalueProduct
    rw [← Equiv.prod_comp (rootsCosetEquiv k lam)]
    rfl
  change f (eigenvalueProduct k lam) = _
  rw [hp, map_prod]
  calc
    _ = ∏ z : rootsOfUnity k ℂ, (ψ lam).val * z.val := by
      exact Fintype.prod_equiv (rootsEquiv F L p ψ k (NeZero.pos k) hkp).toEquiv
        _ _ (fun z => by
          change (ψ (lam * z.val)).val = (ψ lam).val *
            (rootsEquiv F L p ψ k (NeZero.pos k) hkp z).val
          simp only [map_mul, Subgroup.coe_mul, rootsEquiv_val])
    _ = _ := Fintype.prod_equiv (rootsCosetEquiv k (ψ lam).val)
      _ _ (fun _ => rfl)

variable [Fact p.Prime] [CharP L p]
  (φ : MulAut Lˣ) (lam : Lˣ) (hstable : Stable φ k lam)
  [Finite (fixedTorus φ (rank k 1).factorial)]

theorem psi_uniformProduct_one (N : ℕ) [NeZero N] (ε b : ℤ)
    (hpar : Even N ∨ Odd k)
    (hnormalized : (ψ lam).val = chosenRoot k N ε b) :
    (ψ (uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable).val).val =
      primitiveUnit N ^ sourceExponent N k ε b := by
  have hc : (staircase 1).card = 1 := by
    rw [StaircaseDimensionR3.staircase_card_eq]
  have hu : (uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable).val =
      eigenvalueProduct k lam := by
    change (lam ^ k * (-1 : Lˣ) ^ (k-1)) ^ (staircase 1).card = _
    rw [hc, pow_one, eigenvalueProduct_source k F p ψ hkp lam]
  rw [hu, psi_eigenvalueProduct F L p ψ k hkp lam, hnormalized,
    normalized_eigenvalueProduct k N ε b hpar]

variable (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQzero : (Q : L) = 0)

theorem normalized_pairing_one (N : ℕ) [NeZero N] (ε b : ℤ)
    (hQN : Q - 1 = ε * (N : ℤ)) (hpar : Even N ∨ Odd k)
    (hnormalized : (ψ lam).val = chosenRoot k N ε b) (c : fixedTorus φ 1) :
    dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
      (uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable) c =
      (ψ c.val).val ^ (ε * sourceExponent N k ε b) := by
  have hdiv : (N : ℤ) ∣ Q ^ 1 - 1 := by
    rw [pow_one, hQN]
    exact dvd_mul_left _ _
  have hquot : (Q ^ 1 - 1) / (N : ℤ) = ε := by
    rw [pow_one, hQN, Int.mul_ediv_cancel _ (by exact_mod_cast (NeZero.ne N) : (N : ℤ) ≠ 0)]
  have hs : SourceScalarTorusConventionR4.character L p (torsionConvention F L p ψ)
      φ Q hφ hQzero 1 Nat.one_pos
      (uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable) =
      SignedComplexRootsR4.root (N : ℤ) ^ sourceExponent N k ε b := by
    rw [source_character_eq_psi, psi_uniformProduct_one F L p ψ k hkp φ lam hstable
      N ε b hpar hnormalized]
    rfl
  have h := SourceRankOneLatticePairingR5.pairing_eq_source_power L p
    (torsionConvention F L p ψ) φ Q hφ hQzero 1 Nat.one_pos N (NeZero.pos N) hdiv
    (sourceExponent N k ε b)
    (uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable) hs c
  change dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos _ c =
    (ψ (c.val ^ (((Q ^ 1 - 1) / (N : ℤ)) * sourceExponent N k ε b))).val at h
  simpa only [hquot, map_zpow, Subgroup.coe_zpow] using h

include hφ in
theorem fixed_scalar_pow (N : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hQN : Q - 1 = ε * (N : ℤ)) (c : fixedTorus φ 1) : (ψ c.val).val ^ N = 1 := by
  have hc : φ c.val = c.val := by
    have hc : φ^[1] c.val = c.val := c.property
    simpa only [Function.iterate_one] using hc
  have hz : c.val ^ (Q - 1) = 1 := by
    rw [zpow_sub, zpow_one, ← hφ, hc]
    simp
  rw [hQN] at hz
  have hp : c.val ^ N = 1 := by
    rcases hε with rfl | rfl
    · simpa only [one_mul, zpow_natCast] using hz
    · simpa only [neg_one_mul, zpow_neg, zpow_natCast, inv_eq_one] using hz
  have ht := congrArg (fun x : Lˣ => (ψ x).val) hp
  simpa only [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one] using ht

theorem normalized_pairing_rat_primitive (N : ℕ) [NeZero N] (ε b : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hQN : Q - 1 = ε * (N : ℤ)) (hpar : Even N ∨ Odd k)
    (hnormalized : (ψ lam).val = chosenRoot k N ε b)
    (h : ℕ) (hh : 0 < h) (c : fixedTorus φ 1) (horder : orderOf c.val = h) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      (dualCharacter F L p ψ φ Q hφ hQzero 1 Nat.one_pos
        (uniformProduct F L p ψ φ k hkp lam 1 Nat.one_pos hstable) c : ℂ) =
        (s : ℂ) * ((ψ c.val).val : ℂ) ^ b ∧
      IsPrimitiveRoot (((ψ c.val).val : ℂ) ^ b) (h / Nat.gcd h b.natAbs) := by
  have hp := fixed_scalar_pow L p ψ φ Q hφ N ε hε hQN c
  obtain ⟨s, hs, he⟩ := signed_power_rat_mul N k hpar ε b hε (ψ c.val).val hp
  refine ⟨s, hs, ?_, ?_⟩
  · rw [normalized_pairing_one F L p ψ k hkp φ lam hstable Q hφ hQzero
      N ε b hQN hpar hnormalized c]
    exact he
  · apply PrimitivePowerValueFieldR3.primitive_zpow hh
    apply IsPrimitiveRoot.coe_units_iff.mpr
    apply IsPrimitiveRoot.iff_orderOf.mpr
    change orderOf ((PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype (ψ c.val)) = h
    rw [orderOf_injective (PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype
      Subtype.val_injective]
    exact (orderOf_injective ψ.toMonoidHom ψ.injective c.val).trans horder

end Feit.SourceUniformScalarValueR6
