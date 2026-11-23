import Feit.CarterCoefficientSemilinearR17
import Feit.PositiveQuadraticSemilinearR17
import Feit.CarterCoefficientQuadraticDescentR16

/-! The same pointwise lower coefficient return fixes a positive normalized
coefficient average on its original induced carrier. The scalar line action
and trace zero are derived from the actual coefficient operator. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterNormalizedCoefficientFixedR17
open CarterCoefficientIntertwinerR15 ParabolicLeviProjectionR13
open CoinducedSemilinearReturnR13 CarterCoefficientBaseChangeR16
open CoinducedTransportBaseChangeR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G I : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Nonempty I]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L (I → K))
  [Representation.IsIrreducible (coordinateScalarExtension (algebraMap K ℂ) ρ)]
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (S : (Module.End K (I → K))ˣ)
  (hS : ∀ (l : L) (v : I → K),
    S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))
  (γ : K ≃+* K) (A : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K))
  (hA : ∀ (l : L) (v : I → K), A (ρ l v) = ρ l (A v))

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "CP" => Representation.coindV P.subtype ρP
local notation "AK" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn S.val hS)

include hA in
theorem inflate_commutes (p : P) (v : I → K) : A (ρP p v) = ρP p (A v) :=
  hA (projection P L U hLP hUP hdis hfactor p) v

def coefficientEquiv : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP :=
  coindEquiv γ A P.subtype ρP
    (inflate_commutes P L U hLP hUP hdis hfactor ρ γ A hA)

local notation "AC" => coefficientEquiv P L U hLP hUP hdis hfactor ρ γ A hA

theorem normalized_fixed (hout : n ∉ P) (cK : K) (hcK : cK ≠ 0)
    (q : ℚ) (hq : 1 < q)
    (hquad : (cK • AK) ^ 2 = ((q : K) - 1) • (cK • AK) + (q : K) • 1) :
    ∀ f : CP, AC ((cK • AK) f) = (cK • AK) (AC f) := by
  letI : Nontrivial CP := Function.Injective.nontrivial
    (CoinductionSupport.supportedUnit_injective P ρP)
  let ρC := coordinateScalarExtension (algebraMap K ℂ) ρ
  let CF := Representation.coindV P.subtype (inflate P L U hLP hUP hdis hfactor ρC)
  let AF := (coefficientThetaMap P L U hLP hUP hdis hfactor ρC n hn
    (operator (F := ℂ) S.val)
    (CarterCoefficientBaseChangeR16.mapped_covariance L ρ n hn S.val hS)).toLinearMap
  let e : ℂ ⊗[K] CP ≃ₗ[ℂ] CF := coinducedEquiv P L U hLP hUP hdis hfactor ρ
  have he : e.conj ((AK).baseChange ℂ) = AF :=
    coefficientTheta_conjugate P L U hLP hUP hdis hfactor ρ n hn S.val hS
  have hzeroC : LinearMap.trace ℂ CF AF = 0 :=
    CarterCoefficientTraceZeroR16.trace_coefficientThetaMap P L U hLP hUP hdis hfactor
      ρC n hn (operator (F := ℂ) S.val)
      (CarterCoefficientBaseChangeR16.mapped_covariance L ρ n hn S.val hS) hout
  have hzero : LinearMap.trace K CP AK = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero]
    rw [← he, LinearMap.trace_conj', LinearMap.trace_baseChange] at hzeroC
    exact hzeroC
  obtain ⟨a, ha⟩ := CarterCoefficientSemilinearR17.coefficientTheta_return
    (algebraMap K ℂ) L ρ n hn S hS γ A hA U
  have hraw (f : CP) : AC (AK f) = a • AK (AC f) := by
    apply Subtype.ext
    funext x
    exact congrFun (ha f.val) x
  let r : K := (γ cK * a) / cK
  have hr : γ cK * a = r * cK := (div_mul_cancel₀ _ hcK).symm
  have hnormalized (f : CP) : AC ((cK • AK) f) = r • (cK • AK) (AC f) := by
    change AC (cK • AK f) = r • (cK • AK (AC f))
    rw [(AC).map_smulₛₗ, hraw]
    simp only [smul_smul]
    exact congrArg (fun t : K => t • AK (AC f)) hr
  have hline : (AC).conjRingEquiv (cK • AK) = r • (cK • AK) := by
    apply LinearMap.ext
    intro f
    change AC ((cK • AK) ((AC).symm f)) = r • (cK • AK) f
    rw [hnormalized, (AC).apply_symm_apply]
  have hfixed := PositiveQuadraticSemilinearR17.fixed_of_scalar γ AC (cK • AK)
    (by rw [map_smul, hzero, smul_zero]) q hq hquad r hline
  intro f
  have hv := LinearMap.congr_fun hfixed (AC f)
  change AC ((cK • AK) ((AC).symm (AC f))) = (cK • AK) (AC f) at hv
  simpa only [(AC).symm_apply_apply] using hv

include hA in
theorem normalized_fixed_of_value (hout : n ∉ P) (cK : K) (hcK : cK ≠ 0)
    (q : ℚ) (hq : 1 < q)
    (hquad : (cK • AK) ^ 2 = ((q : K) - 1) • (cK • AK) + (q : K) • 1)
    (E : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP)
    (hE : ∀ f : CP, (E f).val = pointwise γ A f.val) :
    ∀ f : CP, E ((cK • AK) f) = (cK • AK) (E f) := by
  have he : E = AC := by
    apply DFunLike.ext
    intro f
    apply Subtype.ext
    exact hE f
  rw [he]
  exact normalized_fixed P L U hLP hUP hdis hfactor ρ n hn S hS γ A hA
    hout cK hcK q hq hquad

end Feit.CarterNormalizedCoefficientFixedR17
