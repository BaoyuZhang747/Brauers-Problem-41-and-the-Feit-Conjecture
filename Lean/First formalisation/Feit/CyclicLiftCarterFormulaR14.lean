import Feit.CyclicLiftSourceTransportR14
import Feit.CarterThetaCoefficientReturnR14

/-! The literal coordinate identity for R(n)^-1 times the raw averaged
lift operator. It uses no fixed-point condition on n and no gallery period. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CyclicLiftCarterFormulaR14
open RadicalSemilinearReturnR13 (transport)
open RadicalAverageProductCompositionR14 (average)
open CarterThetaCoefficientReturnR14 (rationalTheta)

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem translated_average_transport (phi : MulAut G) (n : G)
    (U : Subgroup G) (s : ℚ) (T : Module.End K V) :
    (LinearMap.funLeft K V (fun x : G => x * n⁻¹)).comp
      (((s : K) • average (K := K) U).comp (transport (MulAut.conj n * phi) T)) =
        (rationalTheta (K := K) U n s).comp (transport phi T) := by
  apply LinearMap.ext
  intro f
  funext x
  change (s : K) • ((Nat.card U : K)⁻¹ •
    ∑ u : U, T (f ((MulAut.conj n * phi).symm ((u : G)⁻¹ * (x * n⁻¹))))) =
      (s : K) • ((Nat.card U : K)⁻¹ •
        ∑ u : U, T (f (phi.symm (n⁻¹ * ((u : G)⁻¹ * x)))))
  apply congrArg (fun v : V => (s : K) • ((Nat.card U : K)⁻¹ • v))
  apply Finset.sum_congr rfl
  intro u _
  change T (f (phi.symm (n⁻¹ * ((u : G)⁻¹ * (x * n⁻¹)) * n))) = _
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem source_formula (phi : MulAut G) (L U : Subgroup G) (n : G)
    (Ξ : Representation K (CyclicLiftQuotientR14.carrier phi L n) V) (s : ℚ) :
    (LinearMap.funLeft K V (fun x : G => x * n⁻¹)).comp
      (((s : K) • average (K := K) U).comp (CyclicLiftSourceTransportR14.raw phi L n Ξ)) =
        (rationalTheta (K := K) U n s).comp
          (transport phi (CyclicLiftSourceTransportR14.sourceUnit phi L n Ξ).val) := by
  unfold CyclicLiftSourceTransportR14.raw
  rw [CyclicLiftSourceTransportR14.action_lift]
  exact translated_average_transport phi n U s _

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem source_return (phi : MulAut G) (L U : Subgroup G) (n : G)
    (Ξ : Representation K (CyclicLiftQuotientR14.carrier phi L n) V) (s : ℚ)
    (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (nu : letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
      CyclicLiftQuotientR14.carrier phi L n ⧸
        (CyclicLiftGeometryR14.lower phi L).subgroupOf (CyclicLiftQuotientR14.carrier phi L n) →* Kˣ)
    (γ : K ≃+* K) (A : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (hT : letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
      ∀ v, A ((CyclicLiftSourceTransportR14.sourceUnit phi L n Ξ).val v) =
        (nu (QuotientGroup.mk'
          ((CyclicLiftGeometryR14.lower phi L).subgroupOf (CyclicLiftQuotientR14.carrier phi L n))
          (CyclicLiftQuotientR14.generator phi L n)) : K) •
            (CyclicLiftSourceTransportR14.sourceUnit phi L n Ξ).val (A v)) (f : G → V) :
    CoinducedSemilinearReturnR13.pointwise γ A
      ((LinearMap.funLeft K V (fun x : G => x * n⁻¹)).comp
        (((s : K) • average (K := K) U).comp (CyclicLiftSourceTransportR14.raw phi L n Ξ)) f) =
      (CyclicLiftQuotientR14.transportedLine phi L n hL hn r horder hfix hpow nu
        (CyclicAutomorphismAmbient.generator phi) : K) •
      (LinearMap.funLeft K V (fun x : G => x * n⁻¹)).comp
        (((s : K) • average (K := K) U).comp (CyclicLiftSourceTransportR14.raw phi L n Ξ))
          (CoinducedSemilinearReturnR13.pointwise γ A f) := by
  letI := CyclicLiftQuotientR14.lowerNormal phi L n hL hn
  simp only [source_formula]
  rw [CyclicLiftQuotientR14.transportedLine_generator phi L n hL hn r horder hfix hpow nu]
  exact CarterThetaCoefficientReturnR14.rationalTheta_transport_return γ A U n s phi
    (CyclicLiftSourceTransportR14.sourceUnit phi L n Ξ).val _ hT f

end Feit.CyclicLiftCarterFormulaR14
