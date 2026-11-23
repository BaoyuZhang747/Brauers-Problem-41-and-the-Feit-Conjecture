import Feit.CoinducedRadicalGlueUnitsR13
import Feit.CyclicIrreducibleExtensionScalar

/-! The actual upper operator has the same scalar as its original coefficient
operator whenever the ambient action is trivial and the pair is preserved. -/
noncomputable section
namespace Feit.CoinducedRadicalCentralScalarR13
open CoinducedRadicalGlueOperatorsR13 CoinducedRadicalGlueUnitsR13
  CoinducedAutomorphismTransportR13 RadicalSumAutomorphismCovarianceR12
  CyclicIrreducibleExtension

variable {G V H : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P Q L U W : Subgroup G)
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

local notation "Upper" => upper P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s (fun z => (q z : Module.End ℂ V)) hPP hPQ hqPP hqPQ

theorem upper_scalar (h : H) (hs : s h false = false) (ha : a h = 1)
    (z : ℂˣ) (hq : q h = scalarUnit z) : Upper h = (z : ℂ) • 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [upper_value, hs]
  funext x
  change transport (a h) (q h : Module.End ℂ V) f.val x = (z : ℂ) • f.val x
  rw [ha, transport_apply]
  change (q h : Module.End ℂ V) (f.val x) = (z : ℂ) • f.val x
  rw [hq, scalarUnit_coe]
  rfl

theorem upperUnit_scalar (h : H) (hs : s h false = false) (ha : a h = 1)
    (z : ℂˣ) (hq : q h = scalarUnit z) :
    upperUnit P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
      a s q hPP hPQ hqPP hqPQ h =
        scalarUnit (V := Representation.coindV P.subtype ρP) z := by
  apply Units.ext
  rw [upperUnit_val, scalarUnit_coe]
  exact upper_scalar P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s q hPP hPQ hqPP hqPQ h hs ha z hq

end Feit.CoinducedRadicalCentralScalarR13
