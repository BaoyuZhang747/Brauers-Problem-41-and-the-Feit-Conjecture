import Feit.CoinducedRadicalScalarR12
import Mathlib.GroupTheory.Complement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual opposite-parabolic dimensions and rationally normalized inverse
radical sums. The equal dimensions follow from the original complements and
radical orders; no inverse-map or dimension equality is assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedRadicalNormalizationR12
open CoinducedRadicalIntertwinerR12 CoinducedRadicalScalarR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem card_of_factorization (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
    (hLU : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G)) :
    Nat.card L * Nat.card U = Nat.card P := by
  let f : L × U → P := fun z => ⟨(z.1 : G) * (z.2 : G),
    P.mul_mem (hLP z.1.property) (hUP z.2.property)⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hLU)
      (congrArg (fun p : P => (p : G)) h)
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨l, u, hp⟩ := hfactor p
    exact ⟨(l, u), Subtype.ext hp.symm⟩
  exact (Nat.card_prod L U).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩))

theorem normalized_composites (P Q L U W : Subgroup G)
    (ρP : Representation ℂ P V) (ρQ : Representation ℂ Q V)
    (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
    (hnormU : L ≤ Subgroup.normalizer (U : Set G)) (hnormW : L ≤ Subgroup.normalizer (W : Set G))
    (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
    (hfactorQ : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
    (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
      ρQ (Subgroup.inclusion hLQ l))
    (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
    (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
    (hWP : W ⊓ P = ⊥) (hLU : L ⊓ U = ⊥) (hLW : L ⊓ W = ⊥)
    (k : ℕ) (hk : 0 < k) (hU : Nat.card U = k ^ 2) (hW : Nat.card W = k ^ 2)
    [Representation.IsIrreducible (Representation.coind P.subtype ρP)] :
    let F := transfer P Q L W ρP ρQ hLP hLQ hWQ hnormW hfactorQ hcommon hkernelQ
    let B := transfer Q P L U ρQ ρP hLQ hLP hUP hnormU hfactorP
      (fun l => (hcommon l).symm) hkernelP
    let J := (k : ℂ)⁻¹ • F.toLinearMap
    let K := (k : ℂ)⁻¹ • B.toLinearMap
    K.comp J = 1 ∧ J.comp K = 1 := by
  dsimp only
  let F := transfer P Q L W ρP ρQ hLP hLQ hWQ hnormW hfactorQ hcommon hkernelQ
  let B := transfer Q P L U ρQ ρP hLQ hLP hUP hnormU hfactorP
    (fun l => (hcommon l).symm) hkernelP
  let J := (k : ℂ)⁻¹ • F.toLinearMap
  let K := (k : ℂ)⁻¹ • B.toLinearMap
  change K.comp J = 1 ∧ J.comp K = 1
  have hrev : B.toLinearMap.comp F.toLinearMap =
      (Nat.card U : ℂ) • (1 : Module.End ℂ (Representation.coindV P.subtype ρP)) :=
    reverse_comp P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hscalar : ((k : ℂ)⁻¹ * (k : ℂ)⁻¹) * (Nat.card U : ℂ) = 1 := by
    rw [hU, Nat.cast_pow]
    field_simp [hkC]
  have hleft : K.comp J = 1 := by
    change ((k : ℂ)⁻¹ • B.toLinearMap).comp ((k : ℂ)⁻¹ • F.toLinearMap) = 1
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hrev, smul_smul, smul_smul,
      hscalar, one_smul]
  have hpq : Nat.card P = Nat.card Q := by
    rw [← card_of_factorization P L U hLP hUP hLU hfactorP,
      ← card_of_factorization Q L W hLQ hWQ hLW hfactorQ, hU, hW]
  have hdim : Module.finrank ℂ (Representation.coindV P.subtype ρP) =
      Module.finrank ℂ (Representation.coindV Q.subtype ρQ) := by
    have h : (Module.finrank ℂ (Representation.coindV P.subtype ρP) : ℂ) =
        (Module.finrank ℂ (Representation.coindV Q.subtype ρQ) : ℂ) := by
      rw [finrank_coind, finrank_coind, hpq]
    exact_mod_cast h
  have hleft_apply (x : Representation.coindV P.subtype ρP) : K (J x) = x :=
    congrArg (fun t : Module.End ℂ (Representation.coindV P.subtype ρP) => t x) hleft
  have hinj : Function.Injective J := Function.LeftInverse.injective hleft_apply
  have hsur : Function.Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨hleft, ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hsur y
  change J (K (J x)) = J x
  rw [hleft_apply]

end Feit.CoinducedRadicalNormalizationR12
