import Feit.SplitCoinducedReturnR53
import Feit.CoinducedCoefficientGlueComparisonR13
import Feit.CoordinateOperatorScalarLawsR13

/-! The same arbitrary normalization and upper operator over a coefficient
field embed into their literal complex versions. The proved complex factor
law reflects back through this injective coefficient inclusion. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SplitCoinducedCoefficientR53
open CoinducedCoefficientEmbeddingR13 CoinducedTransportBaseChangeR13
open CoinducedRadicalBaseChangeR13
open CoinducedCoefficientGlueComparisonR13 (embed_smul)
open SplitCoinducedScalarR53

variable {K G I H : Type*} [Field K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Group H]
local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

theorem raw_upper_embed (U : Subgroup G) (b : K) (a : MulAut G)
    (q : Module.End K (I → K)) (ε : Bool) (f : G → I → K) :
    (fun x i => algebraMap K ℂ (SplitCoinducedReturnR53.upperRaw U b a q ε f x i)) =
      SplitCoinducedReturnR53.upperRaw U (algebraMap K ℂ b) a (operator q) ε
        (fun x i => algebraMap K ℂ (f x i)) := by
  cases ε with
  | false =>
      funext x i
      exact (congrFun (operator_apply q (f (a.symm x))) i).symm
  | true =>
      funext x i
      change algebraMap K ℂ (b * (∑ u : U, q (f (a.symm ((u : G)⁻¹ * x)))) i) =
        algebraMap K ℂ b * (∑ u : U,
          operator q (fun j => algebraMap K ℂ (f (a.symm ((u : G)⁻¹ * x)) j))) i
      simp only [Finset.sum_apply, map_mul, map_sum, operator_apply]

variable (P Q L U : Subgroup G)
  (ρP : Representation K P (I → K)) (ρQ : Representation K Q (I → K))
  (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P)
  (hnormU : L ≤ Subgroup.normalizer (U : Set G))
  (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
  (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) = ρQ (Subgroup.inclusion hLQ l))
  (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
  (b : K) (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → Module.End K (I → K))
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : I → K),
    q h (ρP p v) = ρP (CoinducedAutomorphismTransportR13.subgroupEquiv
      (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : I → K),
    q h (ρP p v) = ρQ (CoinducedAutomorphismTransportR13.subgroupEquiv
      (a h) P Q (hPQ h hs) p) (q h v))

local notation "UpperK" => upper P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP
  hcommon hkernelP b a s q hPP hPQ hqPP hqPQ
local notation "RP" => coordinateScalarExtension (algebraMap K ℂ) ρP
local notation "RQ" => coordinateScalarExtension (algebraMap K ℂ) ρQ
local notation "UpperC" => upper P Q L U RP RQ hLP hLQ hUP hnormU hfactorP
  (mapped_common P Q L ρP ρQ hLP hLQ hcommon) (mapped_kernel P U ρP hUP hkernelP)
  (algebraMap K ℂ b) a s (fun h => operator (q h)) hPP hPQ
  (fun h hs => mapped_covariance (a h) P P (hPP h hs) ρP ρP (q h) (hqPP h hs))
  (fun h hs => mapped_covariance (a h) P Q (hPQ h hs) ρP ρQ (q h) (hqPQ h hs))

theorem upper_embed (h : H) (f : Representation.coindV P.subtype ρP) :
    embed (F := ℂ) P ρP (UpperK h f) = UpperC h (embed P ρP f) := by
  apply Subtype.ext
  change (fun x i => algebraMap K ℂ ((UpperK h f).val x i)) = _
  rw [upper_value, upper_value]
  have hr := raw_upper_embed U b (a h) (q h) (s h false) f.val
  cases hs : s h false <;>
    simpa only [SplitCoinducedReturnR53.upperRaw, hs, Bool.false_eq_true,
      ↓reduceIte, LinearMap.comp_apply, CoinducedCoefficientEmbeddingR13.embed] using hr

variable (W : Subgroup G) (hWQ : W ≤ Q)
  (hnormW : L ≤ Subgroup.normalizer (W : Set G))
  (hfactorQ : ∀ z : Q, ∃ l : L, ∃ w : W, (z : G) = (l : G) * (w : G))
  (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
  (hWP : W ⊓ P = ⊥) (hb : b ^ 2 * (Nat.card U : K) = 1)

include hWQ hnormW hfactorQ hkernelQ hWP hb in
theorem upper_factor
    [hirr : Representation.IsIrreducible (Representation.coind P.subtype
      (coordinateScalarExtension (algebraMap K ℂ) ρP))]
    (c : H → H → K)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (g h : H) : (UpperK g).comp (UpperK h) = c g h • UpperK (g * h) := by
  have hbC : (algebraMap K ℂ b) ^ 2 * (Nat.card U : ℂ) = 1 := by
    simpa only [map_mul, map_pow, map_natCast, map_one]
      using congrArg (algebraMap K ℂ) hb
  apply LinearMap.ext
  intro f
  apply embed_injective (F := ℂ) P ρP
  change embed P ρP (UpperK g (UpperK h f)) = embed P ρP (c g h • UpperK (g * h) f)
  rw [upper_embed, upper_embed, embed_smul, upper_embed]
  have he := SplitCoinducedScalarR53.upper_factor P Q L U W RP RQ
    hLP hLQ hUP hWQ hnormU hnormW hfactorP hfactorQ
    (mapped_common P Q L ρP ρQ hLP hLQ hcommon)
    (mapped_kernel P U ρP hUP hkernelP) (mapped_kernel Q W ρQ hWQ hkernelQ)
    hWP (algebraMap K ℂ b) hbC a s (fun z => operator (q z)) hPP hPQ
    (fun z hs => mapped_covariance (a z) P P (hPP z hs) ρP ρP (q z) (hqPP z hs))
    (fun z hs => mapped_covariance (a z) P Q (hPQ z hs) ρP ρQ (q z) (hqPQ z hs))
    (fun x y => algebraMap K ℂ (c x y))
    (CoordinateOperatorScalarLawsR13.operator_factor q c hq) hmapU g h
  exact LinearMap.congr_fun he (embed P ρP f)

include hWQ hnormW hfactorQ hkernelQ hWP hb in
theorem upper_bijective
    [hirr : Representation.IsIrreducible (Representation.coind P.subtype
      (coordinateScalarExtension (algebraMap K ℂ) ρP))]
    (c : H → H → K)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (hqone : q 1 = 1) (hc : ∀ g h, c g h ≠ 0) (h : H) :
    Function.Bijective (UpperK h) := by
  have hleft (f : Representation.coindV P.subtype ρP) :
      UpperK h⁻¹ (UpperK h f) = c h⁻¹ h • f := by
    have he := LinearMap.congr_fun
      (upper_factor P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP hcommon hkernelP
        b a s q hPP hPQ hqPP hqPQ W hWQ hnormW hfactorQ hkernelQ hWP hb
        c hq hmapU h⁻¹ h) f
    simpa only [inv_mul_cancel, upper_one P Q L U ρP ρQ hLP hLQ hUP hnormU
      hfactorP hcommon hkernelP b a s q hPP hPQ hqPP hqPQ hqone,
      LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply] using he
  have hi : Function.Injective (UpperK h) := by
    intro f g he
    apply smul_right_injective (Representation.coindV P.subtype ρP) (hc h⁻¹ h)
    exact (hleft f).symm.trans ((congrArg (UpperK h⁻¹) he).trans (hleft g))
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := UpperK h)).mp hi⟩

end Feit.SplitCoinducedCoefficientR53
