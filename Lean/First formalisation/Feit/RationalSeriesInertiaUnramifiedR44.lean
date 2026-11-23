import Feit.CyclotomicCharacterResidueR12
import Feit.OrdinaryInertiaCoefficientFixed
import Feit.OrdinaryInertiaUnramified
import Feit.PrimeRegularEigenvalues
import Feit.IntegralFunctionBasis

/-! The original B7 basic-set argument, also reusable for E7.
Actual finite inertia fixes the eigenroots of every prime-regular element,
hence its character values. SFT power covariance and the actual primitive
parameter root force the rational series to be stable. The CE basic-set
linear independence then fixes its individual characters. The retained
arithmetic theorem gives ramification index one in the SAME value field.
No regular-value fixedness, series stability, individual fixedness or
unramifiedness is supplied as an input. Exact CE/SFT specialization and
parameter-order divisibility in the chosen coefficient index remain explicit.
Existing root/trace and inertia arithmetic are reused without reconstruction. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalSeriesInertiaUnramifiedR44
open NumberField CyclotomicCharacterResidueR12

variable {G : Type*} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (ell : ℕ) [Fact ell.Prime] (P : Ideal (𝓞 R.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(ell : ℤ)})]

/-- The existing actual eigenroot multiset has the sharper element-order
bound needed at a prime-regular element, not merely the group exponent. -/
theorem eigenroot_pow_order (chi : OrdinaryIrreducibleCharacter G) (g : G)
    (z : CyclotomicCharacterResidueR12.Integers) (hz : z ∈ eigenRoots chi g) :
    z.val ^ orderOf g = 1 := by
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
  apply Subtype.ext
  change r.val ^ orderOf g = 1
  have heigen : Module.End.HasEigenvalue (chi.representation g) r.val :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (chi.representation g) r.val).2
      ((Polynomial.mem_roots (chi.representation g).charpoly_monic.ne_zero).mp r.property)
  obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
  apply smul_left_injective ℂ hv.2
  change r.val ^ orderOf g • v = (1 : ℂ) • v
  rw [one_smul, ← hv.pow_apply (orderOf g), ← map_pow,
    pow_orderOf_eq_one, map_one, Module.End.one_apply]

/-- Actual closure lifts of the chosen finite inertia fix every regular
character value, regardless of which member of the basic set is chosen. -/
theorem regular_coefficient_fixed (h : BrauerRealisationInput G)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hsigma : R.coefficientRestriction sigma ∈ P.inertia Gal(R.field/ℚ))
    (chi : Irr G) (g : PrimeRegularElement (G := G) ell) :
    Irr.galoisConjugate h sigma chi g.val = chi g.val := by
  classical
  letI : NeZero (orderOf g.val) := ⟨(orderOf_pos g.val).ne'⟩
  have hfix (z : CyclotomicCharacterResidueR12.Integers)
      (hz : z ∈ eigenRoots chi.realization g.val) : coefficient sigma z = z := by
    apply Subtype.ext
    change sigma z.val = z.val
    exact R.closure_inertia_fixes_root ell P
      ((Monoid.order_dvd_exponent g.val).trans R.exponent_dvd) g.property.symm
      sigma hsigma z.val (eigenroot_pow_order chi.realization g.val z hz)
  have hm : (eigenRoots chi.realization g.val).map (coefficient sigma) =
      (eigenRoots chi.realization g.val).map id :=
    Multiset.map_congr rfl (fun z hz => hfix z hz)
  have hv : coefficient sigma (value chi.realization g.val) =
      value chi.realization g.val := by
    unfold value
    rw [map_multiset_sum]
    simpa only [Multiset.map_id] using congrArg Multiset.sum hm
  have hclosure := congrArg (fun z : CyclotomicCharacterResidueR12.Integers => z.val) hv
  change sigma (value chi.realization g.val : cyclotomicClosure) =
    (value chi.realization g.val : cyclotomicClosure) at hclosure
  have he : (value chi.realization g.val : cyclotomicClosure) = chi.closureValue g.val := by
    apply Subtype.ext
    exact (value_complex chi.realization g.val).trans
      ((congrFun chi.realization_character g.val).trans (Irr.closureValue_coe chi g.val).symm)
  rw [he] at hclosure
  rw [Irr.galoisConjugate_apply, hclosure, Irr.closureValue_coe]

variable {D : Type*} [Group D] (series : D → Set (Irr G)) (s : D)
  (d : ℕ) [NeZero d] (horder : orderOf s = d)
  (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
  (hdiv : d ∣ R.index) (hprime : ell.Coprime d)
  (h : BrauerRealisationInput G)
  (hSFT : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∀ chi ∈ series s, ∃ k : ℕ, sigma zeta = zeta ^ k ∧
      Irr.galoisConjugate h sigma chi ∈ series (s ^ k))
  (hCE : LinearIndependent ℤ (fun chi : series s =>
    fun g : PrimeRegularElement (G := G) ell => chi.val g.val))
  (hX : X ∈ series s)

include P horder hzeta hdiv hprime hSFT hCE hX in
/-- SFT permutation and CE independence derive individual inertia fixation. -/
theorem series_inertia_fixed
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hsigma : R.coefficientRestriction sigma ∈ P.inertia Gal(R.field/ℚ)) :
    Irr.galoisConjugate h sigma X = X := by
  obtain ⟨k, hk, hmem⟩ := hSFT sigma X hX
  have hfix := R.closure_inertia_fixes_root ell P hdiv hprime sigma hsigma
    zeta hzeta.pow_eq_one
  have hp : zeta ^ k = zeta ^ 1 := by simpa only [pow_one] using hk.symm.trans hfix
  have hmod : Nat.ModEq d k 1 := by
    have hm := (hzeta.isOfFinOrder (NeZero.ne d)).pow_eq_pow_iff_modEq.mp hp
    simpa only [hzeta.eq_orderOf] using hm
  have hs : s ^ k = s := by
    have hsorder : s ^ d = 1 := by simpa only [horder] using pow_orderOf_eq_one s
    simpa only [pow_one] using pow_eq_pow_of_modEq hmod hsorder
  have hmem' : Irr.galoisConjugate h sigma X ∈ series s := by simpa only [hs] using hmem
  have he : (⟨Irr.galoisConjugate h sigma X, hmem'⟩ : series s) = ⟨X, hX⟩ := by
    apply hCE.injective
    funext g
    exact regular_coefficient_fixed R ell P h sigma hsigma X g
  exact congrArg Subtype.val he

include P horder hzeta hdiv hprime hSFT hCE hX in
/-- The original chosen character field is unramified at this prime. -/
theorem characterField_unramified :
    (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 X.field) = 1 := by
  apply R.characterField_unramified_of_inertia_fixed ell P h
  exact series_inertia_fixed R ell P series s d horder zeta hzeta hdiv hprime
    h hSFT hCE hX

/-- Choose the actual finite realization and a prime above ell internally.
Only the parameter order dividing the original group exponent is required. -/
theorem unramified_from_original_series
    (ell : ℕ) [Fact ell.Prime] {D : Type*} [Group D]
    (series : D → Set (Irr G)) (s : D) (d : ℕ) [NeZero d]
    (horder : orderOf s = d) (hdiv : d ∣ Monoid.exponent G)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hprime : ell.Coprime d) (h : BrauerRealisationInput G)
    (hSFT : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, sigma zeta = zeta ^ k ∧
        Irr.galoisConjugate h sigma chi ∈ series (s ^ k))
    (hCE : LinearIndependent ℤ (fun chi : series s =>
      fun g : PrimeRegularElement (G := G) ell => chi.val g.val))
    (hX : X ∈ series s) :
    (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 X.field) = 1 := by
  let R := h.finiteRealiseIrr X
  letI : (Ideal.span {(ell : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime ell
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(ell : ℤ)}) (S := 𝓞 R.field)
  letI := hP
  letI := hPo
  exact characterField_unramified R ell P series s d horder zeta hzeta
    (hdiv.trans R.exponent_dvd) hprime h hSFT hCE hX

end Feit.RationalSeriesInertiaUnramifiedR44
