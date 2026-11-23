import Feit.CoinducedRadicalGlueFactorR13
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Actual invertible upper operators use the same invertible coefficient
operators. Their normal-Levi values are the original right action, derived
from the coinduced-function equation rather than supplied as a restriction. -/
noncomputable section
open scoped Classical
namespace Feit.CoinducedRadicalGlueUnitsR13
open CoinducedRadicalGlueOperatorsR13 CoinducedRadicalGlueFactorR13
  CoinducedAutomorphismTransportR13 CoinducedRadicalEquivalenceR13
  RadicalSumAutomorphismCovarianceR12

variable {G V H : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

variable (P Q L U W : Subgroup G)
  (ρP : Representation ℂ P V) (ρQ : Representation ℂ Q V)
  (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hnormU : L ≤ Subgroup.normalizer (U : Set G))
  (hnormW : L ≤ Subgroup.normalizer (W : Set G))
  (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
  (hfactorQ : ∀ p : Q, ∃ l : L, ∃ w : W, (p : G) = (l : G) * (w : G))
  (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
    ρQ (Subgroup.inclusion hLQ l))
  (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
  (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
  (hWP : W ⊓ P = ⊥) (hLU : L ⊓ U = ⊥) (hLW : L ⊓ W = ⊥)
  (k : ℕ) (hk : 0 < k) (hU : Nat.card U = k ^ 2) (hW : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype ρP)]
  (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → (Module.End ℂ V)ˣ)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : V),
    (q h : Module.End ℂ V) (ρP p v) =
      ρP (subgroupEquiv (a h) P P (hPP h hs) p) ((q h : Module.End ℂ V) v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : V),
    (q h : Module.End ℂ V) (ρP p v) =
      ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) ((q h : Module.End ℂ V) v))

local notation "E" => normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ
  hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
local notation "Upper" => upper P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s (fun z => (q z : Module.End ℂ V)) hPP hPQ hqPP hqPQ

def upperEquiv (h : H) :
    Representation.coindV P.subtype ρP ≃ₗ[ℂ] Representation.coindV P.subtype ρP :=
  if hs : s h false = true then
    (equiv (a h) P Q (hPQ h hs) ρP ρQ
      (LinearMap.GeneralLinearGroup.toLinearEquiv (q h)) (hqPQ h hs)).toLinearEquiv.trans
        (Representation.Equiv.symm E).toLinearEquiv
  else
    (equiv (a h) P P (hPP h (Bool.eq_false_of_not_eq_true hs)) ρP ρP
      (LinearMap.GeneralLinearGroup.toLinearEquiv (q h))
      (hqPP h (Bool.eq_false_of_not_eq_true hs))).toLinearEquiv

local notation "UpperEquiv" => upperEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upperEquiv_toLinearMap (h : H) : (UpperEquiv h).toLinearMap = Upper h := by
  by_cases hs : s h false = true <;> simp only [upperEquiv, upper, hs, ↓reduceDIte] <;> rfl

def upperUnit (h : H) : (Module.End ℂ (Representation.coindV P.subtype ρP))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (UpperEquiv h)

local notation "UpperUnit" => upperUnit P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upperUnit_val (h : H) :
    (UpperUnit h : Module.End ℂ (Representation.coindV P.subtype ρP)) = Upper h :=
  upperEquiv_toLinearMap P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s q hPP hPQ hqPP hqPQ h

theorem upperUnit_one (hq : q 1 = 1) : UpperUnit 1 = 1 := by
  apply Units.ext
  rw [upperUnit_val]
  exact upper_one P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s (fun z => (q z : Module.End ℂ V)) hPP hPQ hqPP hqPQ
    (congrArg (fun z : (Module.End ℂ V)ˣ => (z : Module.End ℂ V)) hq)

theorem upperUnit_factor (c : H → H → ℂ)
    (hq : ∀ g h, (q g : Module.End ℂ V).comp (q h : Module.End ℂ V) =
      c g h • (q (g * h) : Module.End ℂ V))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (g h : H) :
    ((UpperUnit g * UpperUnit h) : Module.End ℂ (Representation.coindV P.subtype ρP)) =
      c g h • (UpperUnit (g * h) : Module.End ℂ (Representation.coindV P.subtype ρP)) := by
  rw [upperUnit_val, upperUnit_val, upperUnit_val, Module.End.mul_eq_comp]
  exact upper_factor P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s (fun z => (q z : Module.End ℂ V)) hPP hPQ hqPP hqPQ c hq hmapU g h

theorem upper_normal_value (h : H) (l : L) (hs : s h false = false)
    (ha : a h = MulAut.conj (l : G))
    (hq : (q h : Module.End ℂ V) = ρP (Subgroup.inclusion hLP l)) :
    Upper h = Representation.coind P.subtype ρP (l : G) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [upper_value, hs]
  funext x
  change transport (a h) (q h : Module.End ℂ V) f.val x = f.val (x * (l : G))
  rw [ha, transport_conj_apply, hq]
  have hf := f.property (Subgroup.inclusion hLP l) ((l : G)⁻¹ * x * (l : G))
  change f.val ((l : G) * ((l : G)⁻¹ * x * (l : G))) =
    ρP (Subgroup.inclusion hLP l) (f.val ((l : G)⁻¹ * x * (l : G))) at hf
  rw [hf.symm]
  congr 1
  group

theorem upperUnit_normal (h : H) (l : L) (hs : s h false = false)
    (ha : a h = MulAut.conj (l : G))
    (hq : (q h : Module.End ℂ V) = ρP (Subgroup.inclusion hLP l)) :
    UpperUnit h = (Representation.coind P.subtype ρP).asGroupHom (l : G) := by
  apply Units.ext
  rw [upperUnit_val, Representation.asGroupHom_apply]
  exact upper_normal_value P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s q hPP hPQ hqPP hqPQ h l hs ha hq

end Feit.CoinducedRadicalGlueUnitsR13
