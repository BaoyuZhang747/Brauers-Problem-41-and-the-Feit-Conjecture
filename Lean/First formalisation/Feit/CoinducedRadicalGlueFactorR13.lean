import Feit.CoinducedRadicalGlueOperatorsR13

/-! The operators constructed on the original plus carrier have exactly the
original coefficient factor. The pair action, actual radical reindexing and
the proved inverse radical products supply all four sign cases. -/
noncomputable section
open scoped Classical
namespace Feit.CoinducedRadicalGlueFactorR13
open CoinducedRadicalGlueOperatorsR13 CoinducedAutomorphismTransportR13
  FiniteFunctionRadicalTraceR12 RadicalSumAutomorphismCovarianceR12

variable {G V H : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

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
  (q : H → Module.End ℂ V)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : V),
    q h (ρP p v) = ρP (subgroupEquiv (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : V),
    q h (ρP p v) = ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) (q h v))

local notation "Upper" => upper P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upper_factor (c : H → H → ℂ)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (g h : H) : (Upper g).comp (Upper h) = c g h • Upper (g * h) := by
  let T : H → Module.End ℂ (G → V) := fun z => transport (a z) (q z)
  let B : Module.End ℂ (G → V) := (k : ℂ)⁻¹ • leftRadicalSum U
  let F : Module.End ℂ (G → V) := (k : ℂ)⁻¹ • leftRadicalSum W
  have hupp (z : H) (f : Representation.coindV P.subtype ρP) :
      (Upper z f).val = if s z false then B (T z f.val) else T z f.val :=
    upper_value P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
      a s q hPP hPQ hqPP hqPQ z f
  have hcomp (v : G → V) : T g (T h v) = c g h • T (g * h) v := by
    exact congrArg (fun D : Module.End ℂ (G → V) => D v)
      (RadicalTransportCompositionR13.family_factor a q c hq g h)
  have hmove (v : G → V) : T g (B v) =
      if s g false then F (T g v) else B (T g v) := by
    cases hg : s g false with
    | false =>
        have hUU : U.map (a g).toMonoidHom = U := by
          simpa only [hg, Bool.false_eq_true, ↓reduceIte] using hmapU g
        exact congrArg (fun D : Module.End ℂ (G → V) => D v)
          (transport_normalized_radical (a g) (q g) U U hUU (k : ℂ)⁻¹)
    | true =>
        have hUW : U.map (a g).toMonoidHom = W := by
          simpa only [hg, ↓reduceIte] using hmapU g
        exact congrArg (fun D : Module.End ℂ (G → V) => D v)
          (transport_normalized_radical (a g) (q g) U W hUW (k : ℂ)⁻¹)
  have hcancel (f : Representation.coindV P.subtype ρP) : B (F f.val) = f.val :=
    reverse_forward_value P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW f
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change (Upper g (Upper h f)).val = c g h • (Upper (g * h) f).val
  rw [hupp, hupp, hupp, permutation_sign_mul]
  cases hg : s g false <;> cases hh : s h false
  · simpa only [hg, hh, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] using hcomp f.val
  · simp only [hg, hh, Bool.xor_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    calc
      T g (B (T h f.val)) = B (T g (T h f.val)) := by
        simpa only [hg, Bool.false_eq_true, ↓reduceIte] using hmove (T h f.val)
      _ = B (c g h • T (g * h) f.val) := congrArg B (hcomp f.val)
      _ = c g h • B (T (g * h) f.val) := B.map_smul _ _
  · simp only [hg, hh, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    rw [hcomp, B.map_smul]
  · simp only [hg, hh, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hgh : s (g * h) false = false := by
      rw [permutation_sign_mul, hg, hh]
      rfl
    let z : Representation.coindV P.subtype ρP :=
      CoinducedAutomorphismTransportR13.map (a (g * h)) P P (hPP (g * h) hgh)
        ρP ρP (q (g * h)) (hqPP (g * h) hgh) f
    have hz : z.val = T (g * h) f.val := rfl
    calc
      B (T g (B (T h f.val))) = B (F (T g (T h f.val))) := by
        apply congrArg B
        simpa only [hg, ↓reduceIte] using hmove (T h f.val)
      _ = B (F (c g h • T (g * h) f.val)) := congrArg (fun v => B (F v)) (hcomp f.val)
      _ = c g h • B (F (T (g * h) f.val)) := by rw [F.map_smul, B.map_smul]
      _ = c g h • T (g * h) f.val := by rw [← hz, hcancel]

end Feit.CoinducedRadicalGlueFactorR13
