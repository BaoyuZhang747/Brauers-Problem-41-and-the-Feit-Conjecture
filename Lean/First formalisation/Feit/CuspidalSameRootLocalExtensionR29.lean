import Feit.CuspidalSignedFamilyExtensionR29
import Feit.SameRootCyclotomicLineR29

/-! Attach the actual local coefficient image and the same chosen root to the
signed cohomology construction. One lower extension precedes all local sigma.
The coefficient field K is arbitrary inside C; only its actual compatible
embedding into the local algebraic closure is used. -/
noncomputable section
namespace Feit.CuspidalSameRootLocalExtensionR29
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftRestrictionR15 (lowerEquiv)
open CyclicLiftInflatedSourceR14 (lowerAction)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {Kv Ω S H : Type*} [Field Kv] [Field Ω] [CharZero Ω] [Algebra ℚ Kv]
  [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  [Group S] [Fintype S] [Group H]
  (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv)
  (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
    j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  (pi : L →* H) (psi : MulAut H)
  (hpi : ∀ l : L, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = psi (pi l))
  (f : ℕ) (horder : orderOf phi = f) (b q : Kvˣ) (thetaH : H → Kv)
  (D : CuspidalSignedFrobeniusFamilyR29.Data Kv H psi f b q thetaH)
  (p r xi : Kv) (t : cyclotomicClosureˣ)
  (hp : p ≠ 0) (hr : r ≠ 0)
  (halpha : (j (t : cyclotomicClosure)) ^ f = algebraMap Kv Ω xi)
  (hb : (b : Kv) = xi * r ^ f) (hq : (q : Kv) = p ^ f)
  (hpowerK : (((t : cyclotomicClosure) : ℂ) ^ f) ∈ K)

local notation "HL" => carrier phi L 1
local notation "NL" => Subgroup.subgroupOf (lower phi L) (carrier phi L 1)

include hcompat hpi horder D hp hr halpha hb hq hpowerK in
theorem exists_extension
    (theta : Irr NL) (hthetaK : theta.field ≤ K)
    (hA : BrauerRealisationInput HL) (hN : BrauerRealisationInput NL)
    (hQ : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      BrauerRealisationInput (HL ⧸ NL))
    (htheta : ∀ l : L, algebraMap Kv Ω (thetaH (pi l)) =
      j (theta.closureValue (lowerEquiv phi L 1 l)))
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input HL Ω j) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∃ X : CharacterExtensions NL theta, ∀ sigma : Ω ≃ₐ[Kv] Ω,
      ∃ ell : HL ⧸ NL →* cyclotomicClosureˣ,
        (ell (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) =
          localRestriction j sigma (t : cyclotomicClosure) / (t : cyclotomicClosure) ∧
        Irr.galoisConjugate hA (localRestriction j sigma) X.val =
          X.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp
            (QuotientGroup.mk' NL)) := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  let Gamma := (localRestriction (Kv := Kv) j).range
  have hfixedPower (tau : Gamma) :
      tau.val ((t : cyclotomicClosure) ^ f) = (t : cyclotomicClosure) ^ f := by
    obtain ⟨sigma, hsigma⟩ := tau.property
    rw [← hsigma]
    exact LocalCyclotomicRestrictionR29.localRestriction_fixes K iK j hcompat sigma
      ((t : cyclotomicClosure) ^ f) hpowerK
  have hg (x : HL ⧸ NL) : x ∈ Subgroup.zpowers
      (QuotientGroup.mk' NL (generator phi L 1)) := by
    rw [CyclicLiftLeviProjectionR25.quotient_generator phi L hL]
    exact Subgroup.mem_top x
  have ho : orderOf (QuotientGroup.mk' NL (generator phi L 1)) = f :=
    CyclicLiftQuotientR14.generator_order phi L 1 hL (Subgroup.one_mem _)
      f horder (map_one phi) (by simpa only [one_pow] using L.one_mem)
  let ell : Gamma → (HL ⧸ NL →* cyclotomicClosureˣ) := fun tau =>
    SameRootCyclotomicLineR29.quotientLine hg f ho t tau.val (hfixedPower tau)
  have hell (tau : Gamma) :
      (ell tau (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) =
        tau.val (t : cyclotomicClosure) / (t : cyclotomicClosure) := by
    change (SameRootCyclotomicLineR29.quotientLine hg f ho t tau.val
      (hfixedPower tau) _ : cyclotomicClosure) = _
    rw [SameRootCyclotomicLineR29.quotientLine_generator, CyclotomicKummerCocycle.ratio_val]
  have hfixed (sigma : Ω ≃ₐ[Kv] Ω) :
      Irr.galoisConjugate hN (localRestriction j sigma) theta = theta := by
    apply (Irr.galoisConjugate_eq_self_iff hN _ theta).mpr
    intro z hz
    exact LocalCyclotomicRestrictionR29.localRestriction_fixes K iK j hcompat sigma z
      (hthetaK hz)
  obtain ⟨X, hX⟩ := CuspidalSignedFamilyExtensionR29.exists_extension phi L hL pi psi hpi
    f horder b q thetaH D p r xi (t : cyclotomicClosure) j hp hr t.ne_zero
    halpha hb hq theta hA hN hQ htheta hfixed hcompare ell hell
  refine ⟨X, ?_⟩
  intro sigma
  exact ⟨ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩,
    hell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩, hX sigma⟩

end Feit.CuspidalSameRootLocalExtensionR29
