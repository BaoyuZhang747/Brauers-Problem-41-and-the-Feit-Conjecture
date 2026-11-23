import Feit.SplitCoinducedScalarR53

/-! The normalization scalar need not be rational. Its actual Galois return
contributes only on the exchanging branch. The final lower carrier is separate
from the coefficient carrier used in induction. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SplitCoinducedReturnR53
open RadicalSemilinearReturnR13 (radical transport pointwise_radical pointwise_transport)
open CoinducedSemilinearReturnR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open SplitCoinducedScalarR53
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Scalar
variable {K : Type*} [Field K]

theorem inverse_root_power_normalizes (x q : K) (hx : x ≠ 0)
    (hxq : x ^ 2 = q) (h : ℕ) : (x⁻¹ ^ h) ^ 2 * q ^ h = 1 := by
  rw [← hxq, ← pow_mul, ← pow_mul, Nat.mul_comm 2 h, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hx)]

theorem inverse_root_power_return (γ : K ≃+* K) (x τ : K)
    (hτ : τ ^ 2 = 1) (hx : γ x = τ * x) (h : ℕ) :
    γ (x⁻¹ ^ h) = τ ^ h * (x⁻¹ ^ h) := by
  have hi : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hτ)
  rw [map_pow, map_inv₀, hx, mul_inv_rev, hi, mul_pow, mul_comm]

theorem parity_return_scalar (τ r : K) (hτ : τ ^ 2 = 1)
    (e h m : ℕ) (hm : m % 2 = (e + h) % 2) (ε : Bool) :
    (if ε then τ ^ h else 1) * (r * τ ^ (e * ε.toNat)) =
      r * τ ^ (m * ε.toNat) := by
  have hp : τ ^ m = τ ^ (e + h) := by
    rw [pow_eq_pow_mod m hτ, pow_eq_pow_mod (e + h) hτ, hm]
  cases ε with
  | false => simp
  | true => simp only [↓reduceIte, Bool.toNat_true, mul_one, hp, pow_add]; ring
end Scalar

section Raw
variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

def upperRaw (U : Subgroup G) (b : K) (a : MulAut G)
    (q : Module.End K V) (ε : Bool) : Module.End K (G → V) :=
  if ε then (b • radical (K := K) U).comp (transport a q) else transport a q

theorem upperRaw_return (γ : K ≃+* K) (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (U : Subgroup G) (b d : K) (hb : γ b = d * b)
    (a : MulAut G) (q : Module.End K V) (ε : Bool) (c : K)
    (hq : ∀ v, T (q v) = c • q (T v)) (f : G → V) :
    pointwise γ T (upperRaw U b a q ε f) =
      ((if ε then d else 1) * c) • upperRaw U b a q ε (pointwise γ T f) := by
  cases ε with
  | false => simpa only [upperRaw, Bool.false_eq_true, ↓reduceIte, one_mul]
      using pointwise_transport γ T a q c hq f
  | true =>
    have hsmul (g : G → V) : pointwise γ T (b • g) = γ b • pointwise γ T g := by
      funext x
      exact T.map_smulₛₗ b (g x)
    change pointwise γ T (b • radical (K := K) U (transport a q f)) =
      (d * c) • (b • radical (K := K) U (transport a q (pointwise γ T f)))
    rw [hsmul, pointwise_radical, pointwise_transport γ T a q c hq,
      (radical (K := K) U).map_smul, hb]
    simp only [smul_smul]
    congr 1
    ring
end Raw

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

local notation "Upper" => upper P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP
  hcommon hkernelP b a s q hPP hPQ hqPP hqPQ

theorem upper_return (γ : K ≃+* K) (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (hT : ∀ p v, T (ρP p v) = ρP p (T v))
    (d : K) (hb : γ b = d * b) (c : H → K)
    (hq : ∀ h v, T (q h v) = c h • q h (T v))
    (h : H) (f : Representation.coindV P.subtype ρP) :
    coindEquiv γ T P.subtype ρP hT (Upper h f) =
      ((if s h false then d else 1) * c h) •
        Upper h (coindEquiv γ T P.subtype ρP hT f) := by
  apply Subtype.ext
  change pointwise γ T (Upper h f).val =
    ((if s h false then d else 1) * c h) •
      (Upper h (coindEquiv γ T P.subtype ρP hT f)).val
  rw [upper_value, upper_value]
  have hf : (coindEquiv γ T P.subtype ρP hT f).val = pointwise γ T f.val := rfl
  rw [hf]
  have hr := upperRaw_return γ T U b d hb (a h) (q h) (s h false) (c h) (hq h) f.val
  cases hs : s h false <;>
    simpa only [upperRaw, hs, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply] using hr

/-- The same return scalar for the original induced carrier and a possibly
different lower carrier. Only the lower coefficient return is supplied. -/
theorem matched_return {Z : Type*} [AddCommGroup Z] [Module K Z]
    (γ : K ≃+* K) (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (S : Z ≃ₛₗ[RingHomClass.toRingHom γ] Z)
    (hT : ∀ p v, T (ρP p v) = ρP p (T v))
    (lower : H → Module.End K Z) (r : H → Kˣ) (τ : K) (hτ : τ ^ 2 = 1)
    (e hnorm m : ℕ) (hm : m % 2 = (e + hnorm) % 2)
    (hb : γ b = τ ^ hnorm * b)
    (hq : ∀ h v, T (q h v) =
      (γ (r h : K) / (r h : K) * τ ^ (e * (s h false).toNat)) • q h (T v))
    (hlower : ∀ h z, S (lower h z) =
      (γ (r h : K) / (r h : K) * τ ^ (m * (s h false).toNat)) • lower h (S z))
    (h : H) (f : Representation.coindV P.subtype ρP) (z : Z) :
    let c := γ (r h : K) / (r h : K) * τ ^ (m * (s h false).toNat)
    coindEquiv γ T P.subtype ρP hT (Upper h f) =
      c • Upper h (coindEquiv γ T P.subtype ρP hT f) ∧
    S (lower h z) = c • lower h (S z) := by
  refine ⟨?_, hlower h z⟩
  have he := upper_return P Q L U ρP ρQ hLP hLQ hUP hnormU hfactorP hcommon
    hkernelP b a s q hPP hPQ hqPP hqPQ γ T hT (τ ^ hnorm) hb
    (fun x => γ (r x : K) / (r x : K) * τ ^ (e * (s x false).toNat)) hq h f
  rw [parity_return_scalar τ (γ (r h : K) / (r h : K)) hτ e hnorm m hm] at he
  exact he
end Carrier
end Feit.SplitCoinducedReturnR53
