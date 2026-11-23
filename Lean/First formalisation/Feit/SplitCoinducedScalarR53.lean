import Feit.CoinducedRadicalScalarR12
import Feit.CoinducedCoefficientTransportR13
import Feit.CoinducedRadicalFieldR13
import Feit.CoinducedRadicalGlueOperatorsR13
import Feit.RadicalTransportCompositionR13
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The literal split-series upper operator with an arbitrary normalization
scalar. The reverse product is obtained from the retained radical trace theorem;
the factor law is then proved on the original coinduced carrier. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SplitCoinducedScalarR53
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalSemilinearReturnR13 (radical transport)

section Carrier
variable {K G V H : Type*} [Field K] [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module K V]
variable (P Q L U : Subgroup G)
  (ρP : Representation K P V) (ρQ : Representation K Q V)
  (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P)
  (hnormU : L ≤ Subgroup.normalizer (U : Set G))
  (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
  (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) = ρQ (Subgroup.inclusion hLQ l))
  (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
  (b : K) (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → Module.End K V)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : V),
    q h (ρP p v) = ρP (subgroupEquiv (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : V),
    q h (ρP p v) = ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) (q h v))

def upper (h : H) : Module.End K (Representation.coindV P.subtype ρP) :=
  if hs : s h false = true then
    (b • (CoinducedRadicalFieldR13.transfer Q P L U ρQ ρP
      hLQ hLP hUP hnormU hfactorP (fun l => (hcommon l).symm) hkernelP).toLinearMap).comp
      (CoinducedCoefficientTransportR13.map (a h) P Q (hPQ h hs)
        ρP ρQ (q h) (hqPQ h hs))
  else
    CoinducedCoefficientTransportR13.map (a h) P P
      (hPP h (Bool.eq_false_of_not_eq_true hs)) ρP ρP (q h)
      (hqPP h (Bool.eq_false_of_not_eq_true hs))

local notation "Upper" => upper P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP
  hcommon hkernelP b a s q hPP hPQ hqPP hqPQ

theorem upper_value (h : H) (f : Representation.coindV P.subtype ρP) :
    (Upper h f).val = if s h false then
      (b • radical (K := K) U) (transport (a h) (q h) f.val)
    else transport (a h) (q h) f.val := by
  by_cases hs : s h false = true
  · simp only [upper, dif_pos hs, if_pos hs]
    rfl
  · simp only [upper, dif_neg hs, if_neg hs]
    rfl

theorem upper_right (h : H) (g : G) (f : Representation.coindV P.subtype ρP) :
    Upper h (Representation.coind P.subtype ρP g f) =
      Representation.coind P.subtype ρP (a h g) (Upper h f) := by
  by_cases hs : s h false = true
  · simp only [upper, dif_pos hs, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [CoinducedCoefficientTransportR13.map_right]
    have he := LinearMap.congr_fun
      ((CoinducedRadicalFieldR13.transfer Q P L U ρQ ρP
        hLQ hLP hUP hnormU hfactorP (fun l => (hcommon l).symm) hkernelP).isIntertwining' (a h g))
      (CoinducedCoefficientTransportR13.map (a h) P Q (hPQ h hs)
        ρP ρQ (q h) (hqPQ h hs) f)
    simp only [LinearMap.comp_apply] at he
    rw [map_smul]
    exact congrArg (fun v => b • v) he
  · simp only [upper, dif_neg hs]
    exact CoinducedCoefficientTransportR13.map_right (a h) P P
      (hPP h (Bool.eq_false_of_not_eq_true hs)) ρP ρP (q h)
      (hqPP h (Bool.eq_false_of_not_eq_true hs)) g f

theorem upper_one (hq : q 1 = 1) : Upper 1 = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [upper_value]
  have hs : s 1 false = false := by rw [map_one]; rfl
  rw [hs]
  funext x
  change q 1 (f.val ((a 1).symm x)) = f.val x
  rw [map_one, hq]
  rfl

theorem upper_normal_value (h : H) (l : L) (hs : s h false = false)
    (ha : a h = MulAut.conj (l : G))
    (hq : q h = ρP (Subgroup.inclusion hLP l)) :
    Upper h = Representation.coind P.subtype ρP (l : G) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [upper_value, hs]
  funext x
  change q h (f.val ((a h).symm x)) = f.val (x * (l : G))
  rw [ha, MulAut.conj_symm_apply, hq]
  have hf := f.property (Subgroup.inclusion hLP l) ((l : G)⁻¹ * x * (l : G))
  change f.val ((l : G) * ((l : G)⁻¹ * x * (l : G))) =
    ρP (Subgroup.inclusion hLP l) (f.val ((l : G)⁻¹ * x * (l : G))) at hf
  rw [hf.symm]
  congr 1
  group

theorem upper_scalar_value (h : H) (c : K) (hs : s h false = false)
    (ha : a h = 1) (hq : q h = c • 1) : Upper h = c • 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [upper_value, hs]
  funext x
  change q h (f.val ((a h).symm x)) = c • f.val x
  rw [ha, hq]
  rfl
end Carrier

section Complex
open CoinducedRadicalIntertwinerR12 CoinducedRadicalScalarR12
open FiniteFunctionRadicalTraceR12 RadicalSumAutomorphismCovarianceR12
open CoinducedRadicalGlueOperatorsR13 (permutation_sign_mul)
variable {G V H : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (P Q L U W : Subgroup G)
  (ρP : Representation ℂ P V) (ρQ : Representation ℂ Q V)
  (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hnormU : L ≤ Subgroup.normalizer (U : Set G))
  (hnormW : L ≤ Subgroup.normalizer (W : Set G))
  (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
  (hfactorQ : ∀ z : Q, ∃ l : L, ∃ w : W, (z : G) = (l : G) * (w : G))
  (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) = ρQ (Subgroup.inclusion hLQ l))
  (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
  (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
  (hWP : W ⊓ P = ⊥)
  [Representation.IsIrreducible (Representation.coind P.subtype ρP)]
  (b : ℂ) (hb : b ^ 2 * (Nat.card U : ℂ) = 1)

include hLP hLQ hUP hWQ hnormU hnormW hfactorP hfactorQ hcommon
  hkernelP hkernelQ hWP hb in
theorem reverse_forward_value (f : Representation.coindV P.subtype ρP) :
    (b • leftRadicalSum U) ((b • leftRadicalSum W) f.val) = f.val := by
  let F := transfer P Q L W ρP ρQ hLP hLQ hWQ hnormW hfactorQ hcommon hkernelQ
  let B := transfer Q P L U ρQ ρP hLQ hLP hUP hnormU hfactorP
    (fun l => (hcommon l).symm) hkernelP
  have hrev : B.toLinearMap.comp F.toLinearMap =
      (Nat.card U : ℂ) • (1 : Module.End ℂ (Representation.coindV P.subtype ρP)) :=
    reverse_comp P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP
  have hscalar : (b * b) * (Nat.card U : ℂ) = 1 := by simpa only [pow_two] using hb
  have he : (b • B.toLinearMap).comp (b • F.toLinearMap) = 1 := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hrev, smul_smul, smul_smul,
      hscalar, one_smul]
  exact congrArg (fun D : Module.End ℂ (Representation.coindV P.subtype ρP) => (D f).val) he

variable (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → Module.End ℂ V)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : V),
    q h (ρP p v) = ρP (subgroupEquiv (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : V),
    q h (ρP p v) = ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) (q h v))

local notation "Upper" => upper P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP
  hcommon hkernelP b a s q hPP hPQ hqPP hqPQ

include hWQ hnormW hfactorQ hkernelQ hWP hb in
theorem upper_factor (c : H → H → ℂ)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (g h : H) : (Upper g).comp (Upper h) = c g h • Upper (g * h) := by
  let T : H → Module.End ℂ (G → V) := fun z => RadicalSumAutomorphismCovarianceR12.transport (a z) (q z)
  let B : Module.End ℂ (G → V) := b • leftRadicalSum U
  let F : Module.End ℂ (G → V) := b • leftRadicalSum W
  have hupp (z : H) (f : Representation.coindV P.subtype ρP) :
      (Upper z f).val = if s z false then B (T z f.val) else T z f.val :=
    upper_value P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP hcommon hkernelP
      b a s q hPP hPQ hqPP hqPQ z f
  have hcomp (v : G → V) : T g (T h v) = c g h • T (g * h) v :=
    congrArg (fun D : Module.End ℂ (G → V) => D v)
      (RadicalTransportCompositionR13.family_factor a q c hq g h)
  have hmove (v : G → V) : T g (B v) =
      if s g false then F (T g v) else B (T g v) := by
    cases hg : s g false with
    | false =>
        have hUU : U.map (a g).toMonoidHom = U := by
          simpa only [hg, Bool.false_eq_true, ↓reduceIte] using hmapU g
        exact congrArg (fun D : Module.End ℂ (G → V) => D v)
          (transport_normalized_radical (a g) (q g) U U hUU b)
    | true =>
        have hUW : U.map (a g).toMonoidHom = W := by
          simpa only [hg, ↓reduceIte] using hmapU g
        exact congrArg (fun D : Module.End ℂ (G → V) => D v)
          (transport_normalized_radical (a g) (q g) U W hUW b)
  have hcancel (f : Representation.coindV P.subtype ρP) : B (F f.val) = f.val :=
    reverse_forward_value P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP b hb f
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

include hWQ hnormW hfactorQ hkernelQ hWP hb in
theorem upper_bijective (c : H → H → ℂ)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (hqone : q 1 = 1) (hc : ∀ g h, c g h ≠ 0) (h : H) :
    Function.Bijective (Upper h) := by
  have hleft (f : Representation.coindV P.subtype ρP) :
      Upper h⁻¹ (Upper h f) = c h⁻¹ h • f := by
    have he := LinearMap.congr_fun
      (upper_factor P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
        hfactorP hfactorQ hcommon hkernelP hkernelQ hWP b hb
        a s q hPP hPQ hqPP hqPQ c hq hmapU h⁻¹ h) f
    simpa only [inv_mul_cancel, upper_one P Q L U ρP ρQ hLP hLQ hUP hnormU
      hfactorP hcommon hkernelP b a s q hPP hPQ hqPP hqPQ hqone,
      LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply] using he
  have hi : Function.Injective (Upper h) := by
    intro f g he
    apply smul_right_injective (Representation.coindV P.subtype ρP) (hc h⁻¹ h)
    exact (hleft f).symm.trans ((congrArg (Upper h⁻¹) he).trans (hleft g))
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := Upper h)).mp hi⟩
end Complex
end Feit.SplitCoinducedScalarR53
