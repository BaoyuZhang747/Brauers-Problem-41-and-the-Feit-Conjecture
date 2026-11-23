import Feit.PrincipalLineCoefficientSupportR21
import Feit.CarterCoefficientTraceZeroR16
import Feit.PositiveQuadraticSemilinearComparisonR21

/-! The constructed cross-source coefficient equivalence carries the chosen
positive normalized average to the chosen positive target average. Support
gives the scalar, actual trace zero gives independence, and the two positive
quadratic laws force both that scalar and the parameters to agree. -/

noncomputable section
namespace Feit.PrincipalLineCoefficientNormalizationR21
open Representation ParabolicLeviProjectionR13 CarterCoefficientIntertwinerR15
open PrincipalLineCoefficientTransportR21 PrincipalLineCoefficientSupportR21
open CarterCoefficientSupportSpaceR16

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G : Type*} [Group G] [Fintype G]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (lam : L →* ℂˣ) (σ : ℂ ≃+* ℂ)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (S₁ S₂ : (Module.End ℂ (Fin 1 → ℂ))ˣ)
  (hS₁ : ∀ (l : L) (v : Fin 1 → ℂ),
    S₁.val (linearCharacterRepresentation lam (inverseLeviAction L n hn l) v) =
      linearCharacterRepresentation lam l (S₁.val v))
  (hS₂ : ∀ (l : L) (v : Fin 1 → ℂ),
    S₂.val (linearCharacterRepresentation (coefficientLine lam σ)
      (inverseLeviAction L n hn l) v) =
      linearCharacterRepresentation (coefficientLine lam σ) l (S₂.val v))
  (c₁ c₂ : ℂ)

local notation "ρ₁" => linearCharacterRepresentation lam
local notation "ρ₂" => linearCharacterRepresentation (coefficientLine lam σ)
local notation "X₁" => inflate P L U hLP hUP hdis hfactor ρ₁
local notation "X₂" => inflate P L U hLP hUP hdis hfactor ρ₂
local notation "M₁" => coefficientThetaMap P L U hLP hUP hdis hfactor ρ₁ n hn S₁.val hS₁
local notation "M₂" => coefficientThetaMap P L U hLP hUP hdis hfactor ρ₂ n hn S₂.val hS₂
local notation "T₁" => c₁ • IntertwiningMap.toLinearMap M₁
local notation "T₂" => c₂ • IntertwiningMap.toLinearMap M₂
local notation "E" => PrincipalLineCoefficientTransportR21.coindEquiv P.subtype
  (projection P L U hLP hUP hdis hfactor) lam σ

theorem normalized_conjugate
    (hout : n ∉ P) (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U)
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hquad₁ : T₁ ^ 2 = ((q₁ : ℂ) - 1) • T₁ + (q₁ : ℂ) • 1)
    (hquad₂ : T₂ ^ 2 = ((q₂ : ℂ) - 1) • T₂ + (q₂ : ℂ) • 1) :
    (E).conjRingEquiv T₁ = T₂ ∧ q₁ = q₂ := by
  let e : coindV P.subtype X₁ ≃ₛₗ[σ.toRingHom] coindV P.subtype X₂ := E
  change e.conjRingEquiv T₁ = T₂ ∧ q₁ = q₂
  letI : IsIrreducible ρ₂ := linearCharacterRepresentation_irreducible _
  letI : Nontrivial (coindV P.subtype X₂) := Function.Injective.nontrivial
    (CoinductionSupport.supportedUnit_injective P X₂)
  have hs : c₁ • M₁ ∈ supportSpace P X₁ n :=
    (supportSpace P X₁ n).smul_mem c₁
      (coefficient_mem P L U hLP hUP hdis hfactor ρ₁ n hn S₁ hS₁)
  have hs' := (supportSpace_transport_iff P
    (projection P L U hLP hUP hdis hfactor) lam σ (c₁ • M₁) n).mpr hs
  obtain ⟨a, ha⟩ := CarterCoefficientSupportLineR16.exists_scalar_of_support
    P L U hLP hUP hdis hfactor ρ₂ n hn S₂ hS₂ hinter _ hs'
  have htrace : LinearMap.trace ℂ (coindV P.subtype X₂) T₂ = 0 := by
    rw [map_smul, CarterCoefficientTraceZeroR16.trace_coefficientThetaMap
      P L U hLP hUP hdis hfactor ρ₂ n hn S₂.val hS₂ hout, smul_zero]
  have hT₂ : T₂ ≠ 0 := by
    intro hz
    have hq0 : (q₂ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (lt_trans zero_lt_one hq₂).ne'
    exact smul_ne_zero hq0
      (one_ne_zero : (1 : Module.End ℂ (coindV P.subtype X₂)) ≠ 0)
      (by simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_zero, zero_add]
        using hquad₂.symm)
  have hc₂ : c₂ ≠ 0 := by
    intro hz
    apply hT₂
    simp only [hz, zero_smul]
  have hline : e.conjRingEquiv T₁ = (a / c₂) • T₂ := by
    have hv := congrArg (fun A : IntertwiningMap
      (coind P.subtype X₂) (coind P.subtype X₂) => A.toLinearMap) ha
    change e.conjRingEquiv T₁ = a • IntertwiningMap.toLinearMap M₂ at hv
    rw [smul_smul, div_mul_cancel₀ a hc₂]
    exact hv
  have hind := TraceZeroOperatorIndependenceR16.linearIndependent_one T₂ hT₂ htrace
  exact PositiveQuadraticSemilinearComparisonR21.conjugate_eq_of_scalar
    σ e T₁ T₂ hind q₁ q₂ hq₁ hq₂ hquad₁ hquad₂ (a / c₂) hline

theorem normalized_transport
    (hout : n ∉ P) (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U)
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hquad₁ : T₁ ^ 2 = ((q₁ : ℂ) - 1) • T₁ + (q₁ : ℂ) • 1)
    (hquad₂ : T₂ ^ 2 = ((q₂ : ℂ) - 1) • T₂ + (q₂ : ℂ) • 1) :
    (∀ f : coindV P.subtype X₁, E (T₁ f) = T₂ (E f)) ∧ q₁ = q₂ := by
  let e : coindV P.subtype X₁ ≃ₛₗ[σ.toRingHom] coindV P.subtype X₂ := E
  change (∀ f : coindV P.subtype X₁, e (T₁ f) = T₂ (e f)) ∧ q₁ = q₂
  obtain ⟨he, hq⟩ := normalized_conjugate P L U hLP hUP hdis hfactor
    lam σ n hn S₁ S₂ hS₁ hS₂ c₁ c₂ hout hinter q₁ q₂ hq₁ hq₂ hquad₁ hquad₂
  change e.conjRingEquiv T₁ = T₂ at he
  refine ⟨?_, hq⟩
  intro f
  have hv := LinearMap.congr_fun he (e f)
  change e (T₁ (e.symm (e f))) = T₂ (e f) at hv
  simpa only [e.symm_apply_apply] using hv

end Feit.PrincipalLineCoefficientNormalizationR21
