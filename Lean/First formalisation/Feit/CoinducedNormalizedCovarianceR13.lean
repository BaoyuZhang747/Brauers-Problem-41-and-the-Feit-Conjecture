import Feit.CoinducedAutomorphismTransportR13
import Feit.CoinducedRadicalEquivalenceR13

/-! The actual normalized radical equivalence has the expected coefficient
transport formula on the actual mapped coinduced carriers. The same k and
the actual image of the radical are retained. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedNormalizedCovarianceR13
open CoinducedRadicalEquivalenceR13 RadicalSumAutomorphismCovarianceR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

variable (P Q L U W : Subgroup G)
  (ρP : Representation ℂ P V) (ρQ : Representation ℂ Q V)
  (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hnormU : L ≤ Subgroup.normalizer (U : Set G))
  (hnormW : L ≤ Subgroup.normalizer (W : Set G))
  (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
  (hfactorQ : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G) = (l : G) * (w : G))
  (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
    ρQ (Subgroup.inclusion hLQ l))
  (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
  (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
  (hWP : W ⊓ P = ⊥) (hLU : L ⊓ U = ⊥) (hLW : L ⊓ W = ⊥)
  (k : ℕ) (hk : 0 < k) (hU : Nat.card U = k ^ 2) (hW : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype ρP)]

theorem normalized_transport_value (a : MulAut G) (P' Q' W' : Subgroup G)
    (hP : P.map a.toMonoidHom = P') (hQ : Q.map a.toMonoidHom = Q')
    (hW' : W.map a.toMonoidHom = W')
    (ρP' : Representation ℂ P' V) (ρQ' : Representation ℂ Q' V)
    (q : Module.End ℂ V)
    (hqP : ∀ (p : P) (v : V), q (ρP p v) =
      ρP' (CoinducedAutomorphismTransportR13.subgroupEquiv a P P' hP p) (q v))
    (hqQ : ∀ (s : Q) (v : V), q (ρQ s v) =
      ρQ' (CoinducedAutomorphismTransportR13.subgroupEquiv a Q Q' hQ s) (q v))
    (f : Representation.coindV P.subtype ρP) (x : G) :
    (CoinducedAutomorphismTransportR13.map a Q Q' hQ ρQ ρQ' q hqQ
      (normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
        hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW f)).val x =
      (k : ℂ)⁻¹ • ∑ w : W',
        (CoinducedAutomorphismTransportR13.map a P P' hP ρP ρP' q hqP f).val
          ((w : G)⁻¹ * x) := by
  simp only [CoinducedAutomorphismTransportR13.map_apply, normalizedEquiv_apply]
  exact congrFun (congrArg (fun R : Module.End ℂ (G → V) => R f.val)
    (transport_normalized_radical a q W W' hW' (k : ℂ)⁻¹)) x

end Feit.CoinducedNormalizedCovarianceR13
