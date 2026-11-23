import Feit.CoinducedRadicalNormalizationR12

/-! The representation equivalence is the actual rationally normalized radical
sum. Its inverse is the opposite sum, using the two proved products rather
than a choice of inverse or a supplied equivalence. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedRadicalEquivalenceR13
open CoinducedRadicalIntertwinerR12 CoinducedRadicalNormalizationR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

variable (P Q L U W : Subgroup G)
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
  [Representation.IsIrreducible (Representation.coind P.subtype ρP)]

def normalizedEquiv :
    (Representation.coind P.subtype ρP).Equiv (Representation.coind Q.subtype ρQ) := by
  let F := (k : ℂ)⁻¹ •
    transfer P Q L W ρP ρQ hLP hLQ hWQ hnormW hfactorQ hcommon hkernelQ
  let B := (k : ℂ)⁻¹ •
    transfer Q P L U ρQ ρP hLQ hLP hUP hnormU hfactorP
      (fun l => (hcommon l).symm) hkernelP
  have h := normalized_composites P Q L U W ρP ρQ hLP hLQ hUP hWQ
    hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ
    hWP hLU hLW k hk hU hW
  change B.toLinearMap.comp F.toLinearMap = 1 ∧
    F.toLinearMap.comp B.toLinearMap = 1 at h
  exact Representation.Equiv.mk
    (LinearEquiv.ofLinearMap F.toLinearMap B.toLinearMap h.2 h.1)
    F.isIntertwining'

theorem normalizedEquiv_apply (f : Representation.coindV P.subtype ρP) (x : G) :
    (normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW f).val x =
        (k : ℂ)⁻¹ • ∑ w : W, f.val ((w : G)⁻¹ * x) := rfl

theorem normalizedEquiv_symm_apply (f : Representation.coindV Q.subtype ρQ) (x : G) :
    ((normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW).symm f).val x =
        (k : ℂ)⁻¹ • ∑ u : U, f.val ((u : G)⁻¹ * x) := rfl

end Feit.CoinducedRadicalEquivalenceR13
