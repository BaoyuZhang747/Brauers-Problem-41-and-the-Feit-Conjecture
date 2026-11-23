import Feit.CoinducedCoefficientGlueR13
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! The actual coefficient-field upper operators are invertible: each branch
uses the same invertible lower operator and, for the exchanging branch, the
proved opposite radical equivalence. Their semilinear return keeps one cochain. -/
noncomputable section
open scoped Classical
namespace Feit.CoinducedCoefficientUnitsR13
open CoinducedCoefficientGlueR13 CoinducedCoefficientTransportR13
  CoinducedRadicalFieldEquivalenceR13 CoinducedSemilinearReturnR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G I H : Type*} [Field K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Group H]

local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

variable (P Q L U W : Subgroup G)
  (ρP : Representation K P (I → K)) (ρQ : Representation K Q (I → K))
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
  [Representation.IsIrreducible (Representation.coind P.subtype
    (coordinateScalarExtension (algebraMap K ℂ) ρP))]
  (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → (Module.End K (I → K))ˣ)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : (I → K)),
    (q h : Module.End K (I → K)) (ρP p v) =
      ρP (subgroupEquiv (a h) P P (hPP h hs) p) ((q h : Module.End K (I → K)) v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : (I → K)),
    (q h : Module.End K (I → K)) (ρP p v) =
      ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) ((q h : Module.End K (I → K)) v))

local notation "E" => normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ
  hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
local notation "Upper" => upper P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s (fun z => (q z : Module.End K (I → K))) hPP hPQ hqPP hqPQ

def upperEquiv (h : H) :
    Representation.coindV P.subtype ρP ≃ₗ[K] Representation.coindV P.subtype ρP :=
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

def upperUnit (h : H) : (Module.End K (Representation.coindV P.subtype ρP))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (UpperEquiv h)

local notation "UpperUnit" => upperUnit P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upperUnit_val (h : H) :
    (UpperUnit h : Module.End K (Representation.coindV P.subtype ρP)) = Upper h :=
  upperEquiv_toLinearMap P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s q hPP hPQ hqPP hqPQ h

theorem upperUnit_one (hq : q 1 = 1) : UpperUnit 1 = 1 := by
  apply Units.ext
  rw [upperUnit_val]
  exact upper_one P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s (fun z => (q z : Module.End K (I → K))) hPP hPQ hqPP hqPQ
    (congrArg (fun z : (Module.End K (I → K))ˣ => (z : Module.End K (I → K))) hq)

theorem upperUnit_return (γ : K ≃+* K)
    (T : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K))
    (hT : ∀ p v, T (ρP p v) = ρP p (T v))
    (v : H → Kˣ)
    (hq : ∀ h x, T ((q h : Module.End K (I → K)) x) =
      (v h : K) • (q h : Module.End K (I → K)) (T x))
    (h : H) (f : Representation.coindV P.subtype ρP) :
    coindEquiv γ T P.subtype ρP hT
        ((UpperUnit h : Module.End K (Representation.coindV P.subtype ρP)) f) =
      (v h : K) • (UpperUnit h : Module.End K (Representation.coindV P.subtype ρP))
        (coindEquiv γ T P.subtype ρP hT f) := by
  rw [upperUnit_val]
  exact upper_return P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s (fun z => (q z : Module.End K (I → K))) hPP hPQ hqPP hqPQ γ T hT v hq h f

end Feit.CoinducedCoefficientUnitsR13
