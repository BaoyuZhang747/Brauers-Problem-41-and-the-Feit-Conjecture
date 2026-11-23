import Feit.CoinducedCoefficientGlueComparisonR13
import Feit.CoordinateOperatorScalarLawsR13
import Feit.CoinducedRadicalGlueFactorR13

/-! The actual upper factor is reflected from the proved complex identity.
Normal and scalar values follow directly from the same function formula. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedCoefficientGlueLawsR13
open CoinducedCoefficientEmbeddingR13 CoinducedTransportBaseChangeR13
open CoinducedRadicalBaseChangeR13 CoinducedCoefficientGlueComparisonR13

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

theorem upper_factor (c : H → H → K)
    (hq : ∀ g h, (q g).comp (q h) = c g h • q (g * h))
    (hmapU : ∀ h, U.map (a h).toMonoidHom = if s h false then W else U)
    (g h : H) : (UpperK g).comp (UpperK h) = c g h • UpperK (g * h) := by
  apply LinearMap.ext
  intro f
  apply embed_injective (F := ℂ) P ρP
  change embed P ρP (UpperK g (UpperK h f)) = embed P ρP (c g h • UpperK (g * h) f)
  rw [upper_embed, upper_embed, embed_smul, upper_embed]
  have hmul := CoinducedRadicalGlueFactorR13.upper_factor P Q L U W RP RQ
    hLP hLQ hUP hWQ hnormU hnormW hfactorP hfactorQ
    (mapped_common P Q L ρP ρQ hLP hLQ hcommon)
    (mapped_kernel P U ρP hUP hkernelP) (mapped_kernel Q W ρQ hWQ hkernelQ)
    hWP hLU hLW k hk hU hW a s (fun z => operator (q z)) hPP hPQ
    (fun z hs => mapped_covariance (a z) P P (hPP z hs) ρP ρP (q z) (hqPP z hs))
    (fun z hs => mapped_covariance (a z) P Q (hPQ z hs) ρP ρQ (q z) (hqPQ z hs))
    (fun x y => algebraMap K ℂ (c x y))
    (CoordinateOperatorScalarLawsR13.operator_factor q c hq) hmapU g h
  exact LinearMap.congr_fun hmul (embed P ρP f)

theorem upper_normal_value (h : H) (l : L) (hs : s h false = false)
    (ha : a h = MulAut.conj (l : G))
    (hq : q h = ρP (Subgroup.inclusion hLP l)) :
    UpperK h = Representation.coind P.subtype ρP (l : G) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [CoinducedCoefficientGlueR13.upper_value, hs]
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
    (ha : a h = 1) (hq : q h = c • 1) : UpperK h = c • 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [CoinducedCoefficientGlueR13.upper_value, hs]
  funext x
  change q h (f.val ((a h).symm x)) = c • f.val x
  rw [ha, hq]
  rfl

end Feit.CoinducedCoefficientGlueLawsR13
