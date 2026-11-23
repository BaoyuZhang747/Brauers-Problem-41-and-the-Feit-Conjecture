import Feit.CenteredUnitaryCoefficientTraceR3
import Feit.CenteredUnitaryHeisenbergR3
import Feit.FiniteHeisenbergIsomorphismR3

/-! The actual normal-subgroup square and Heisenberg-character transport
for coefficient maps to the transformed signed Hermitian form. The target
normal subgroup is identified with its literal U2 inside U1, and its theta
uses the actual descended trace. The final specialization is p-power
Frobenius, not a stabilizer assertion for the original chosen form. -/

noncomputable section
namespace Feit.CenteredUnitaryFrobeniusTransportR3
open CenteredUnitaryCoefficientGroupsR3 CenteredUnitaryCoefficientTraceR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

abbrev transformedUpper := transformedFiltration F K hquad lengths τ 1 (by decide)

def transformedNormal : Subgroup (transformedUpper F K hquad lengths τ) :=
  (normal F K hquad lengths).map
    (filtrationEquiv F K hquad lengths τ 1 (by decide)).toMonoidHom

instance transformedNormal_normal : (transformedNormal F K hquad lengths τ).Normal :=
  Subgroup.Normal.map (inferInstance : (normal F K hquad lengths).Normal)
    (filtrationEquiv F K hquad lengths τ 1 (by decide)).toMonoidHom
    (filtrationEquiv F K hquad lengths τ 1 (by decide)).surjective

theorem filtrationEquiv_mem_normal (u : upper F K hquad lengths) :
    filtrationEquiv F K hquad lengths τ 1 zero_lt_one u ∈ transformedNormal F K hquad lengths τ ↔
      u ∈ normal F K hquad lengths := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hvu := (filtrationEquiv F K hquad lengths τ 1 (by decide)).injective he
    change v ∈ normal F K hquad lengths at hv
    exact hvu ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- The transported subgroup is literally the next transformed filtration. -/
theorem transformedNormal_eq_subgroupOf :
    transformedNormal F K hquad lengths τ =
      (transformedFiltration F K hquad lengths τ 2 (by decide)).subgroupOf
        (transformedUpper F K hquad lengths τ) := by
  ext v
  obtain ⟨u, rfl⟩ := (filtrationEquiv F K hquad lengths τ 1 (by decide)).surjective v
  rw [filtrationEquiv_mem_normal]
  change u.val ∈ unitaryFiltration F K hquad lengths 2 (by decide) ↔
    unitsEquiv K lengths τ u.val ∈ transformedFiltration F K hquad lengths τ 2 (by decide)
  constructor
  · intro hu
    exact ⟨u.val, hu, rfl⟩
  · rintro ⟨w, hw, he⟩
    have hwu := (unitsEquiv K lengths τ).injective he
    change w ∈ unitaryFiltration F K hquad lengths 2 (by decide) at hw
    exact hwu ▸ hw

/-- Literal inclusion of the same matrix unit in the transformed U2. -/
def normalToSecond : transformedNormal F K hquad lengths τ →*
    transformedFiltration F K hquad lengths τ 2 (by decide) where
  toFun v := ⟨v.val.val, (transformedNormal_eq_subgroupOf F K hquad lengths τ).le v.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem normalToSecond_val (v : transformedNormal F K hquad lengths τ) :
    (normalToSecond F K hquad lengths τ v).val = v.val.val := rfl

def normalEquiv : normal F K hquad lengths ≃* transformedNormal F K hquad lengths τ :=
  FiniteHeisenbergIsomorphismR3.restriction (normal F K hquad lengths)
    (transformedNormal F K hquad lengths τ)
    (filtrationEquiv F K hquad lengths τ 1 (by decide))
    (filtrationEquiv_mem_normal F K hquad lengths τ)

/-- The U1 restriction and U2 coefficient map are the same actual matrix map. -/
theorem normalToSecond_equiv (v : normal F K hquad lengths) :
    normalToSecond F K hquad lengths τ (normalEquiv F K hquad lengths τ v) =
      filtrationEquiv F K hquad lengths τ 2 (by decide)
        (nextSubgroupEquiv F K hquad lengths 1 (by decide) v) := by
  apply Subtype.ext
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (σ : F ≃ₐ[ZMod p] F)

def transformedNormalTheta : transformedNormal F K hquad lengths τ →* ℂˣ :=
  (transformedTheta F K hquad lengths τ p σ).comp (normalToSecond F K hquad lengths τ)

theorem normalTheta_equiv (v : normal F K hquad lengths) :
    transformedNormalTheta F K hquad lengths τ p σ (normalEquiv F K hquad lengths τ v) =
      theta F K hquad lengths p v := by
  change transformedTheta F K hquad lengths τ p σ
    (normalToSecond F K hquad lengths τ (normalEquiv F K hquad lengths τ v)) = _
  rw [normalToSecond_equiv, theta_equiv]
  rfl

theorem algebraMap_transformedNormalTrace
    (hστ : ∀ a : F, τ (algebraMap F K a) = algebraMap F K (σ a))
    (v : transformedNormal F K hquad lengths τ) :
    algebraMap F K (transformedTraceHom F K hquad lengths τ p σ
      (normalToSecond F K hquad lengths τ v)).toAdd =
        Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * (v.val.val.val - 1)) :=
  algebraMap_transformedTraceHom F K hquad lengths τ p σ hστ _

instance transformedUpper_finite : Finite (transformedUpper F K hquad lengths τ) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

/-- The target irreducible is constructed from its actual theta and the
transported, proved Heisenberg hypotheses. -/
def transformedEta : Irr (transformedUpper F K hquad lengths τ) :=
  FiniteHeisenbergIsomorphismR3.transportedCharacter (normal F K hquad lengths)
    (transformedNormal F K hquad lengths τ)
    (filtrationEquiv F K hquad lengths τ 1 (by decide))
    (filtrationEquiv_mem_normal F K hquad lengths τ)
    (theta F K hquad lengths p) (transformedNormalTheta F K hquad lengths τ p σ)
    (normalTheta_equiv F K hquad lengths τ p σ)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p)

theorem transformedEta_apply (u : upper F K hquad lengths) :
    transformedEta F K hquad lengths τ p σ
      (filtrationEquiv F K hquad lengths τ 1 (by decide) u) =
        CenteredUnitaryHeisenbergR3.eta F K hquad lengths p u :=
  FiniteHeisenbergIsomorphismR3.transportedCharacter_apply (normal F K hquad lengths)
    (transformedNormal F K hquad lengths τ)
    (filtrationEquiv F K hquad lengths τ 1 (by decide))
    (filtrationEquiv_mem_normal F K hquad lengths τ)
    (theta F K hquad lengths p) (transformedNormalTheta F K hquad lengths τ p σ)
    (normalTheta_equiv F K hquad lengths τ p σ)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p) u

theorem transformedEta_degree : (transformedEta F K hquad lengths τ p σ).degree =
    (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p).degree :=
  FiniteHeisenbergIsomorphismR3.transportedCharacter_degree (normal F K hquad lengths)
    (transformedNormal F K hquad lengths τ)
    (filtrationEquiv F K hquad lengths τ 1 (by decide))
    (filtrationEquiv_mem_normal F K hquad lengths τ)
    (theta F K hquad lengths p) (transformedNormalTheta F K hquad lengths τ p σ)
    (normalTheta_equiv F K hquad lengths τ p σ)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p)

theorem transformedEta_field : (transformedEta F K hquad lengths τ p σ).field =
    (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p).field :=
  FiniteHeisenbergIsomorphismR3.transportedCharacter_field (normal F K hquad lengths)
    (transformedNormal F K hquad lengths τ)
    (filtrationEquiv F K hquad lengths τ 1 (by decide))
    (filtrationEquiv_mem_normal F K hquad lengths τ)
    (theta F K hquad lengths p) (transformedNormalTheta F K hquad lengths τ p σ)
    (normalTheta_equiv F K hquad lengths τ p σ)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p)

end Feit.CenteredUnitaryFrobeniusTransportR3

namespace Feit.CenteredUnitaryPrimeFrobeniusR3
open CenteredUnitaryFrobeniusTransportR3

variable (p : ℕ) [Fact p.Prime]
    (F K : Type*) [Field F] [Finite F] [Field K] [Algebra (ZMod p) F] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def frobeniusEta := transformedEta F K hquad lengths
  (coefficientFrobenius p F K hquad) p (baseFrobenius p F)

/-- Literal p-power coefficient Frobenius transports the constructed eta
to the character of the transformed signed Hermitian group. -/
theorem frobeniusEta_apply (u : CenteredUnitaryThetaRadicalR3.upper F K hquad lengths) :
    frobeniusEta p F K hquad lengths (filtrationFrobenius p F K hquad lengths 1 (by decide) u) =
      CenteredUnitaryHeisenbergR3.eta F K hquad lengths p u :=
  transformedEta_apply F K hquad lengths (coefficientFrobenius p F K hquad)
    p (baseFrobenius p F) u

theorem frobeniusEta_field : (frobeniusEta p F K hquad lengths).field =
    (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p).field :=
  transformedEta_field F K hquad lengths (coefficientFrobenius p F K hquad)
    p (baseFrobenius p F)

end Feit.CenteredUnitaryPrimeFrobeniusR3
