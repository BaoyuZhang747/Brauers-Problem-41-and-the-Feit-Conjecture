import Feit.CoinducedRadicalFieldEquivalenceR13
import Feit.CoinducedCoefficientTransportR13
import Feit.RadicalSemilinearReturnR13
import Mathlib.Data.Bool.Basic

/-! The actual two-branch upper operator is built over the SAME lower coefficient
field. The original normalized radical inverse supplies the exchanging branch;
one lower semilinear return supplies the identical scalar on this upper carrier. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedCoefficientGlueR13
open CoinducedRadicalFieldEquivalenceR13 CoinducedCoefficientTransportR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CoinducedSemilinearReturnR13 RadicalSemilinearReturnR13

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

local notation "E" => normalizedEquiv P Q L U W ρP ρQ hLP hLQ hUP hWQ
  hnormU hnormW hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW

variable (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → Module.End K (I → K))
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : I → K),
    q h (ρP p v) = ρP (subgroupEquiv (a h) P P (hPP h hs) p) (q h v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : I → K),
    q h (ρP p v) = ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) (q h v))

def upper (h : H) : Module.End K (Representation.coindV P.subtype ρP) :=
  if hs : s h false = true then
    (Representation.Equiv.symm E).toLinearMap.comp
      (CoinducedCoefficientTransportR13.map (a h) P Q (hPQ h hs)
        ρP ρQ (q h) (hqPQ h hs))
  else
    CoinducedCoefficientTransportR13.map (a h) P P
      (hPP h (Bool.eq_false_of_not_eq_true hs)) ρP ρP (q h)
      (hqPP h (Bool.eq_false_of_not_eq_true hs))

local notation "Upper" => upper P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upper_value (h : H) (f : Representation.coindV P.subtype ρP) :
    (Upper h f).val = if s h false then
      ((k : K)⁻¹ • radical (K := K) U) (transport (a h) (q h) f.val)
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
    rw [CoinducedCoefficientTransportR13.map_right]
    exact LinearMap.congr_fun ((Representation.Equiv.symm E).isIntertwining' (a h g)) _
  · simp only [upper, dif_neg hs]
    exact CoinducedCoefficientTransportR13.map_right (a h) P P (hPP h (Bool.eq_false_of_not_eq_true hs))
      ρP ρP (q h) (hqPP h (Bool.eq_false_of_not_eq_true hs)) g f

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

theorem upper_return (γ : K ≃+* K)
    (T : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K))
    (hT : ∀ p v, T (ρP p v) = ρP p (T v))
    (v : H → Kˣ)
    (hq : ∀ h x, T (q h x) = (v h : K) • q h (T x))
    (h : H) (f : Representation.coindV P.subtype ρP) :
    coindEquiv γ T P.subtype ρP hT (Upper h f) =
      (v h : K) • Upper h (coindEquiv γ T P.subtype ρP hT f) := by
  apply Subtype.ext
  change pointwise γ T (Upper h f).val =
    (v h : K) • (Upper h (coindEquiv γ T P.subtype ρP hT f)).val
  rw [upper_value, upper_value]
  have hf : (coindEquiv γ T P.subtype ρP hT f).val = pointwise γ T f.val := rfl
  rw [hf]
  have hret := upperRaw_return γ T U k (a h) (q h) (s h false) (v h : K) (hq h) f.val
  cases hs : s h false <;>
    simpa only [upperRaw, hs, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply] using hret

end Feit.CoinducedCoefficientGlueR13
