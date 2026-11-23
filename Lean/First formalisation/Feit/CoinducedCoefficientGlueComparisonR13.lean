import Feit.CoinducedCoefficientGlueR13
import Feit.CoinducedTransportBaseChangeR13
import Feit.CoinducedRadicalGlueOperatorsR13

/-! The actual coefficient-field upper operator maps to the complex upper
operator with the same branches, subgroup action and lower matrices. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedCoefficientGlueComparisonR13
open CoinducedCoefficientEmbeddingR13 CoinducedTransportBaseChangeR13
open CoinducedRadicalBaseChangeR13

variable {K G I H : Type*} [Field K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Group H]
local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

theorem raw_upper_embed (U : Subgroup G) (k : ℕ) (a : MulAut G)
    (q : Module.End K (I → K)) (b : Bool) (f : G → I → K) :
    (fun x i => algebraMap K ℂ (RadicalSemilinearReturnR13.upperRaw U k a q b f x i)) =
      RadicalSemilinearReturnR13.upperRaw U k a (operator q) b
        (fun x i => algebraMap K ℂ (f x i)) := by
  cases b with
  | false =>
      funext x i
      exact (congrFun (operator_apply q (f (a.symm x))) i).symm
  | true =>
      funext x i
      change algebraMap K ℂ ((k : K)⁻¹ *
        (∑ u : U, q (f (a.symm ((u : G)⁻¹ * x)))) i) =
        (k : ℂ)⁻¹ * (∑ u : U,
          operator q (fun j => algebraMap K ℂ (f (a.symm ((u : G)⁻¹ * x)) j))) i
      simp only [Finset.sum_apply, map_mul, map_inv₀, map_natCast, map_sum, operator_apply]

theorem embed_smul (P : Subgroup G) (ρ : Representation K P (I → K))
    (c : K) (f : Representation.coindV P.subtype ρ) :
    embed (F := ℂ) P ρ (c • f) = algebraMap K ℂ c • embed P ρ f := by
  apply Subtype.ext
  funext x i
  exact map_mul (algebraMap K ℂ) c (f.val x i)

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
  (q : H → Module.End K (I → K))
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : I → K),
    q h (ρP p v) = ρP (CoinducedAutomorphismTransportR13.subgroupEquiv
      (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : I → K),
    q h (ρP p v) = ρQ (CoinducedAutomorphismTransportR13.subgroupEquiv
      (a h) P Q (hPQ h hs) p) (q h v))

local notation "UpperK" => CoinducedCoefficientGlueR13.upper P Q L U W ρP ρQ
  hLP hLQ hUP hWQ hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ
  hWP hLU hLW k hk hU hW a s q hPP hPQ hqPP hqPQ
local notation "RP" => coordinateScalarExtension (algebraMap K ℂ) ρP
local notation "RQ" => coordinateScalarExtension (algebraMap K ℂ) ρQ
local notation "UpperC" => CoinducedRadicalGlueOperatorsR13.upper P Q L U W RP RQ
  hLP hLQ hUP hWQ hnormU hnormW hfactorP hfactorQ
  (mapped_common P Q L ρP ρQ hLP hLQ hcommon)
  (mapped_kernel P U ρP hUP hkernelP) (mapped_kernel Q W ρQ hWQ hkernelQ)
  hWP hLU hLW k hk hU hW a s (fun h => operator (q h)) hPP hPQ
  (fun h hs => mapped_covariance (a h) P P (hPP h hs) ρP ρP (q h) (hqPP h hs))
  (fun h hs => mapped_covariance (a h) P Q (hPQ h hs) ρP ρQ (q h) (hqPQ h hs))

theorem upper_embed (h : H) (f : Representation.coindV P.subtype ρP) :
    embed (F := ℂ) P ρP (UpperK h f) = UpperC h (embed P ρP f) := by
  apply Subtype.ext
  change (fun x i => algebraMap K ℂ ((UpperK h f).val x i)) = _
  rw [CoinducedCoefficientGlueR13.upper_value,
    CoinducedRadicalGlueOperatorsR13.upper_value]
  have hr := raw_upper_embed U k (a h) (q h) (s h false) f.val
  cases hs : s h false <;>
    simpa only [RadicalSemilinearReturnR13.upperRaw, hs, Bool.false_eq_true,
      ↓reduceIte, LinearMap.comp_apply, RadicalSemilinearReturnR13.radical_complex,
      RadicalSemilinearReturnR13.transport_complex, CoinducedCoefficientEmbeddingR13.embed] using hr

end Feit.CoinducedCoefficientGlueComparisonR13
