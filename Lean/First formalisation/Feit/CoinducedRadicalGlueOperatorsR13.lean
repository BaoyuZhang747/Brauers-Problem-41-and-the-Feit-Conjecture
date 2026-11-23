import Feit.CoinducedRadicalEquivalenceR13
import Feit.CoinducedAutomorphismTransportR13
import Feit.RadicalTransportCompositionR13
import Mathlib.Data.Bool.Basic

/-! The actual operator on the original plus carrier is inverse pullback when
the original pair action preserves the sign, and the proved opposite radical
equivalence after inverse pullback when it exchanges the signs. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedRadicalGlueOperatorsR13
open CoinducedRadicalEquivalenceR13 CoinducedAutomorphismTransportR13
  FiniteFunctionRadicalTraceR12 RadicalSumAutomorphismCovarianceR12

variable {G V H : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

theorem permutation_sign_mul (s : H →* Equiv.Perm Bool) (g h : H) :
    s (g * h) false = Bool.xor (s g false) (s h false) := by
  have ht : s g true = !(s g false) := Bool.eq_not_iff.mpr (by
    intro he
    have htf : true = false := (s g).injective he
    cases htf)
  rw [map_mul]
  change s g (s h false) = Bool.xor (s g false) (s h false)
  cases hh : s h false with
  | false => simp only [hh, Bool.xor_false]
  | true => simpa only [hh, Bool.xor_true] using ht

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

local notation "E" => normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ
  hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW

include Q L ρQ hLP hLQ hUP hWQ hnormU hnormW hfactorP hfactorQ hcommon
  hkernelP hkernelQ hWP hLU hLW hk hU hW in
theorem reverse_forward_value (f : Representation.coindV P.subtype ρP) :
    ((k : ℂ)⁻¹ • leftRadicalSum U)
      (((k : ℂ)⁻¹ • leftRadicalSum W) f.val) = f.val := by
  have hback : ((Representation.Equiv.symm E) (E f)).val =
      ((k : ℂ)⁻¹ • leftRadicalSum U) (E f).val := by
    funext x
    exact normalizedEquiv_symm_apply P Q L U W ρP ρQ hLP hLQ hUP hWQ
      hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW
      k hk hU hW (E f) x
  have hfwd : (E f).val = ((k : ℂ)⁻¹ • leftRadicalSum W) f.val := by
    funext x
    exact normalizedEquiv_apply P Q L U W ρP ρQ hLP hLQ hUP hWQ
      hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW
      k hk hU hW f x
  rw [hfwd] at hback
  exact hback.symm.trans (congrArg Subtype.val (Representation.Equiv.symm_apply_apply E f))

variable (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → Module.End ℂ V)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : V),
    q h (ρP p v) = ρP (subgroupEquiv (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : V),
    q h (ρP p v) = ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) (q h v))

def upper (h : H) : Module.End ℂ (Representation.coindV P.subtype ρP) :=
  if hs : s h false = true then
    (Representation.Equiv.symm E).toLinearMap.comp
      (CoinducedAutomorphismTransportR13.map (a h) P Q (hPQ h hs)
        ρP ρQ (q h) (hqPQ h hs))
  else
    CoinducedAutomorphismTransportR13.map (a h) P P
      (hPP h (Bool.eq_false_of_not_eq_true hs)) ρP ρP (q h)
      (hqPP h (Bool.eq_false_of_not_eq_true hs))

local notation "Upper" => upper P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upper_value (h : H) (f : Representation.coindV P.subtype ρP) :
    (Upper h f).val = if s h false then
      ((k : ℂ)⁻¹ • leftRadicalSum U) (transport (a h) (q h) f.val)
    else transport (a h) (q h) f.val := by
  by_cases hs : s h false = true
  · simp only [upper, dif_pos hs, if_pos hs]
    funext x
    exact normalizedEquiv_symm_apply P Q L U W ρP ρQ hLP hLQ hUP hWQ
      hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW
      k hk hU hW _ x
  · simp only [upper, dif_neg hs, if_neg hs]
    rfl

theorem upper_right (h : H) (g : G) (f : Representation.coindV P.subtype ρP) :
    Upper h (Representation.coind P.subtype ρP g f) =
      Representation.coind P.subtype ρP (a h g) (Upper h f) := by
  by_cases hs : s h false = true
  · simp only [upper, dif_pos hs, LinearMap.comp_apply]
    rw [map_right]
    exact LinearMap.congr_fun ((Representation.Equiv.symm E).isIntertwining' (a h g)) _
  · simp only [upper, dif_neg hs]
    exact map_right (a h) P P (hPP h (Bool.eq_false_of_not_eq_true hs))
      ρP ρP (q h) (hqPP h (Bool.eq_false_of_not_eq_true hs)) g f

theorem upper_one (hq : q 1 = 1) : Upper 1 = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [upper_value]
  have hs : s 1 false = false := by rw [map_one]; rfl
  rw [hs]
  change transport (a 1) (q 1) f.val = f.val
  rw [map_one, hq, RadicalTransportCompositionR13.transport_one]
  rfl

end Feit.CoinducedRadicalGlueOperatorsR13
