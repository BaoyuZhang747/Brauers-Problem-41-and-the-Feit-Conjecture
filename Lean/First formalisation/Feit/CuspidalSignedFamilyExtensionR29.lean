import Feit.CuspidalNormalizedFamilyR29
import Feit.CuspidalSignedVirtualBridgeR29
import Feit.LocalCyclotomicRestrictionR29

/-! A single extension selected from the complete signed cohomology family.
The acting coefficient group is the actual image of local restriction. Each
local lift is used only to prove a return equation for an already fixed family.
The extension itself is chosen once, before every local automorphism. -/
noncomputable section
open scoped BigOperators
namespace Feit.CuspidalSignedFamilyExtensionR29
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftRestrictionR15 (lowerEquiv)
open CyclicLiftInflatedSourceR14 (lowerAction)
open LocalCyclotomicRestrictionR29 (localRestriction localRestriction_commutes)

variable {K Ω S H : Type*} [Field K] [Field Ω] [CharZero Ω] [Algebra ℚ K]
  [Algebra K Ω] [IsScalarTower ℚ K Ω]
  [Group S] [Fintype S] [Group H]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  (pi : L →* H) (psi : MulAut H)
  (hpi : ∀ l : L, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = psi (pi l))
  (f : ℕ) (horder : orderOf phi = f) (b q : Kˣ) (thetaH : H → K)
  (D : CuspidalSignedFrobeniusFamilyR29.Data K H psi f b q thetaH)
  (p r xi : K) (alpha : cyclotomicClosure) (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (hp : p ≠ 0) (hr : r ≠ 0) (ha : alpha ≠ 0)
  (halpha : (j alpha) ^ f = algebraMap K Ω xi)
  (hb : (b : K) = xi * r ^ f) (hq : (q : K) = p ^ f)

local notation "HL" => carrier phi L 1
local notation "NL" => Subgroup.subgroupOf (lower phi L) (carrier phi L 1)

include hpi horder D hp hr ha halpha hb hq in
theorem exists_extension
    (theta : Irr NL)
    (hA : BrauerRealisationInput HL) (hN : BrauerRealisationInput NL)
    (hQ : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      BrauerRealisationInput (HL ⧸ NL))
    (htheta : ∀ l : L, algebraMap K Ω (thetaH (pi l)) =
      j (theta.closureValue (lowerEquiv phi L 1 l)))
    (hfixed : ∀ sigma : Ω ≃ₐ[K] Ω,
      Irr.galoisConjugate hN (localRestriction j sigma) theta = theta)
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input HL Ω j)
    (ell : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      (localRestriction (Kv := K) j).range → (HL ⧸ NL →* cyclotomicClosureˣ))
    (hell : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      ∀ tau : (localRestriction (Kv := K) j).range,
        (ell tau (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) =
          tau.val alpha / alpha) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∃ X : CharacterExtensions NL theta, ∀ sigma : Ω ≃ₐ[K] Ω,
      Irr.galoisConjugate hA (localRestriction j sigma) X.val =
        X.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine
          (ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩)).comp (QuotientGroup.mk' NL)) := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  letI : IsCyclic (HL ⧸ NL) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨_, CyclicLiftLeviProjectionR25.quotient_generator phi L hL⟩
  have hja : j alpha ≠ 0 := (map_ne_zero j).2 ha
  let R := CuspidalNormalizedFamilyR29.representation phi L hL pi psi hpi
    f horder b q thetaH D p r xi (j alpha) hp hr hja halpha hb hq
  obtain ⟨beta, hbeta⟩ := CuspidalNormalizedFamilyR29.exists_virtual_family
    phi L hL pi psi hpi f horder b q thetaH D p r xi (j alpha) hp hr hja halpha hb hq
    j hcompare
  let eps : Fin D.count → ℤ := fun i => (-1) ^ D.degree i
  let traces := fun i a => (R i).character a
  let B := CuspidalSignedVirtualBridgeR29.signedSum eps beta
  let d : ℤ := ∑ i, eps i * (D.multiplicity i : ℤ)
  have hres : ∀ n : NL, VirtualCharacter.character B n = (d : ℂ) * theta n := by
    apply CuspidalSignedVirtualBridgeR29.restriction j eps beta traces hbeta NL theta D.multiplicity
    intro i n
    obtain ⟨l, rfl⟩ := (lowerEquiv phi L 1).surjective n
    change (R i).character (lowerHom phi L 1 l) = _
    rw [CuspidalNormalizedFamilyR29.character_lowerHom, htheta, map_mul, map_natCast]
  have hcoprime : d.natAbs.Coprime (Nat.card (HL ⧸ NL)) := by
    rcases D.signedMultiplicity with hd | hd
    · change d = 1 at hd
      simp only [hd, Int.natAbs_one, Nat.coprime_one_left_iff]
    · change d = -1 at hd
      simp only [hd, Int.natAbs_neg, Int.natAbs_one, Nat.coprime_one_left_iff]
  have hdnonzero : (d : ℂ) ≠ 0 := by
    rcases D.signedMultiplicity with hd | hd
    · change d = 1 at hd
      simp only [hd, Int.cast_one, ne_eq, one_ne_zero, not_false_eq_true]
    · change d = -1 at hd
      simp only [hd, Int.cast_neg, Int.cast_one, ne_eq, neg_ne_zero, one_ne_zero,
        not_false_eq_true]
  have hinv (a : HL) (n : NL) : theta (conjugationAction NL a n) = theta n := by
    apply mul_left_cancel₀ hdnonzero
    rw [← hres, ← hres]
    simp only [conjugationAction_apply_coe, VirtualCharacter.character, Irr.apply_conj]
  let Gamma := (localRestriction (Kv := K) j).range
  let t : Gamma → (HL ⧸ NL →* ℂˣ) := fun tau =>
    CuspidalSignedVirtualBridgeR29.complexLine (ell tau)
  have hfixGamma : ∀ tau : Gamma, Irr.galoisConjugate hN tau.val theta = theta := by
    intro tau
    obtain ⟨sigma, hsigma⟩ := tau.property
    rw [← hsigma]
    exact hfixed sigma
  have hreturn : ∀ tau : Gamma, VirtualCharacter.galois hA tau.val B =
      VirtualCharacter.twist B ((t tau).comp (QuotientGroup.mk' NL)) := by
    intro tau
    obtain ⟨sigma, hsigma⟩ := tau.property
    apply CuspidalSignedVirtualBridgeR29.galois_return j eps beta traces hbeta hA
      sigma.toRingEquiv tau.val
      (fun z => (localRestriction_commutes j sigma z).symm.trans (congrArg (fun s => j (s z)) hsigma))
      ((ell tau).comp (QuotientGroup.mk' NL))
    intro i a
    let nu : HL ⧸ NL →* Ωˣ := (Units.map j.toMonoidHom).comp (ell tau)
    have hnu : (nu (QuotientGroup.mk' NL (generator phi L 1)) : Ω) =
        sigma (j alpha) / j alpha := by
      change j (ell tau (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) = _
      rw [hell, ← hsigma]
      exact LocalCyclotomicRestrictionR29.localRestriction_ratio j sigma alpha
    exact CuspidalNormalizedFamilyR29.character_return phi L hL pi psi hpi
      f horder b q thetaH D p r xi (j alpha) hp hr hja halpha hb hq i sigma nu hnu a
  obtain ⟨X, hX⟩ := CyclicCoprimeVirtualExtensionR11.exists_extension NL theta hA hN hQ
    hinv Gamma hfixGamma B d hres hcoprime t hreturn
  exact ⟨X, fun sigma => hX ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩⟩

end Feit.CuspidalSignedFamilyExtensionR29
