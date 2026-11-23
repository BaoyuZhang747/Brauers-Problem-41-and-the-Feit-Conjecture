import Feit.CuspidalSameRootLocalExtensionR29
import Feit.OriginalAdjointLocalValuesR29

/-! Twisted E6 uses the full scalar b = xi*q^m of F-squared, including odd m.
The actual square root of p lies in K. Its mth power normalizes the original
signed family at period 2f without reindexing or discarding any q factor.
One extension is chosen before all coefficient automorphisms. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedFullScalarLocalR38
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)

/-- The square-root normalization works for every integer exponent. -/
theorem square_root_power {K : Type*} [Field K] (s p : K)
    (hs : s ^ 2 = p) (m : ℤ) (f : ℕ) :
    (s ^ m) ^ (2 * f) = (p ^ f) ^ m := by
  have he : (s ^ m) ^ (2 * f) = (s ^ (2 * f)) ^ m := by
    simpa only [zpow_natCast] using zpow_comm s m ((2 * f : ℕ) : ℤ)
  rw [he, pow_mul, hs]

/-- The same original quotient family gives a local lower extension with the
prescribed root ratio, for arbitrary characteristic and the actual period 2f. -/
theorem exists_extension
    {Kv Omega S H : Type*} [Field Kv] [Field Omega] [CharZero Omega]
    [Algebra ℚ Kv] [Algebra Kv Omega] [IsScalarTower ℚ Kv Omega]
    [Group S] [Fintype S] [Group H] [Finite H]
    (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv)
    (j : cyclotomicClosure →ₐ[ℚ] Omega)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Omega (iK ⟨z, hz⟩))
    (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
    (pi : L →* H) (psi : MulAut H) (lambda : Irr L) (thetaH : Irr H)
    (hquot : OriginalAdjointQuotientInputR29.Input phi L hL pi psi lambda thetaH)
    (hlambdaK : lambda.field ≤ K) (p f : ℕ) (hp : p ≠ 0)
    (horder : orderOf phi = 2 * f)
    (b q0 : Kˣ) (xi s : K) (m : ℤ)
    (hs : s ^ 2 = (p : K))
    (hb : (b : K) = xi * ((p : K) ^ f) ^ m)
    (hq : (q0 : K) = (p : K) ^ (2 * f))
    (alpha : cyclotomicClosureˣ)
    (halpha : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = (xi : ℂ))
    (theta : Irr (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)))
    (htheta : ∀ l : L, theta (lowerEquiv phi L 1 l) = lambda l)
    (hA : BrauerRealisationInput (carrier phi L 1))
    (hN : BrauerRealisationInput (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)))
    (hQ : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      BrauerRealisationInput (carrier phi L 1 ⧸
        Subgroup.subgroupOf (lower phi L) (carrier phi L 1)))
    (family : CuspidalSignedFrobeniusFamilyR29.Data Kv H psi (2 * f)
      (Units.map iK.toMonoidHom b) (Units.map iK.toMonoidHom q0)
      (OriginalAdjointLocalValuesR29.localValues phi L hL pi psi lambda thetaH
        hquot K hlambdaK iK))
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input (carrier phi L 1) Omega j) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∃ X : CharacterExtensions
        (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)) theta,
      ∀ tau : Omega ≃ₐ[Kv] Omega,
        ∃ ell : (carrier phi L 1 ⧸
            Subgroup.subgroupOf (lower phi L) (carrier phi L 1)) →* cyclotomicClosureˣ,
          (ell (QuotientGroup.mk'
            (Subgroup.subgroupOf (lower phi L) (carrier phi L 1))
            (CyclicLiftQuotientR14.generator phi L 1)) : cyclotomicClosure) =
              LocalCyclotomicRestrictionR29.localRestriction j tau
                (alpha : cyclotomicClosure) / (alpha : cyclotomicClosure) ∧
          Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) X.val =
            X.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp
              (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)))) := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  have hs0 : s ≠ 0 := by
    intro hz
    have h := hs
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
    exact (Nat.cast_ne_zero.mpr hp) h.symm
  have hr0 : iK (s ^ m) ≠ 0 := by
    intro hz
    apply zpow_ne_zero m hs0
    apply iK.toRingHom.injective
    change iK (s ^ m) = iK 0
    simpa only [map_zero] using hz
  have hp0 : (p : Kv) ≠ 0 := by
    simpa only [map_natCast, map_zero] using
      iK.toRingHom.injective.ne (Nat.cast_ne_zero.mpr hp : (p : K) ≠ 0)
  have hnorm : (s ^ m) ^ (2 * f) = ((p : K) ^ f) ^ m :=
    square_root_power s (p : K) hs m f
  have hbLocal : (Units.map iK.toMonoidHom b : Kv) =
      iK xi * (iK (s ^ m)) ^ (2 * f) := by
    change iK (b : K) = _
    rw [hb, map_mul, ← hnorm, map_pow]
  have hqLocal : (Units.map iK.toMonoidHom q0 : Kv) = (p : Kv) ^ (2 * f) := by
    change iK (q0 : K) = _
    rw [hq, map_pow, map_natCast]
  have hpowerK : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) ∈ K := by
    rw [halpha]
    exact xi.property
  have halphaLocal : (j (alpha : cyclotomicClosure)) ^ (2 * f) =
      algebraMap Kv Omega (iK xi) := by
    rw [← map_pow, hcompat _ hpowerK]
    apply congrArg (fun z : K => algebraMap Kv Omega (iK z))
    apply Subtype.ext
    simpa only [IntermediateField.coe_pow] using halpha
  have hthetaK : theta.field ≤ K :=
    OriginalAdjointLocalValuesR29.lower_field_le phi L lambda K hlambdaK theta htheta
  have hvalues (l : L) : algebraMap Kv Omega
      (OriginalAdjointLocalValuesR29.localValues phi L hL pi psi lambda thetaH
        hquot K hlambdaK iK (pi l)) = j (theta.closureValue (lowerEquiv phi L 1 l)) :=
    OriginalAdjointLocalValuesR29.lower_value_dictionary phi L hL pi psi
      lambda thetaH hquot K hlambdaK iK j hcompat theta htheta l
  exact CuspidalSameRootLocalExtensionR29.exists_extension
    K iK j hcompat phi L hL pi psi hquot.2.1 (2 * f) horder
    (Units.map iK.toMonoidHom b) (Units.map iK.toMonoidHom q0)
    (OriginalAdjointLocalValuesR29.localValues phi L hL pi psi lambda thetaH
      hquot K hlambdaK iK) family
    (p : Kv) (iK (s ^ m)) (iK xi) alpha hp0 hr0 halphaLocal hbLocal hqLocal
    hpowerK theta hthetaK hA hN hQ hvalues hcompare

end Feit.E6TwistedFullScalarLocalR38
