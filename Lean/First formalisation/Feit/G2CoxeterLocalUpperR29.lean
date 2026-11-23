import Feit.G2CoxeterEigenspacePullbackR29
import Feit.G2CoxeterUniformScalarNormalizationR29
import Feit.CyclicAutomorphismRepresentationR14
import Feit.G2OriginalScalarInertiaR28
import Feit.SemilinearCharacterTransportR22
import Feit.CyclotomicVirtualTraceComparisonInputR29
import Feit.LocalCyclotomicRestrictionR29
import Feit.SameRootCyclotomicLineR29
import Feit.CuspidalSignedVirtualBridgeR29

/-! The original Coxeter eigenkernel gives one local character extension.
The geometric pullback and its literal normal trace are fixed before the root
and every coefficient automorphism. The normalized operator, coefficient line,
virtual comparison, normal invariance and actual character extension are
deductions. The existing d=1 virtual selector avoids any new comparison input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.G2CoxeterLocalUpperR29
open EndomorphismFixedPeriodR11 G2CoxeterOriginalGalleryR29
open CyclicAutomorphismAmbient
open G2CoxeterUniformScalarNormalizationR29

variable {X B : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  (D : Geometry (B := B) sigma f hr)
  {Kv Ω W : Type*} [Field Kv] [CharZero Kv] [Algebra ℚ Kv]
  [Field Ω] [CharZero Ω] [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  [AddCommGroup W] [Module Kv W] [FiniteDimensional Kv W]
  (P : (G2CoxeterEigenspacePullbackR29.admissible D)ᵐᵒᵖ →* Module.End Kv W)
  (xi r : Kvˣ) (hrsq : (r : Kv) ^ 2 = -3)
  (j : cyclotomicClosure →ₐ[ℚ] Ω) (alpha : cyclotomicClosureˣ)
  (halpha : Units.map j.toMonoidHom alpha ^ (2 * f) =
    Units.map (algebraMap Kv Ω).toMonoidHom (xi ^ (f + 1)))
  (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "V" => G2CoxeterEigenspacePullbackR29.eigenSpace D P xi
local notation "rho" => G2CoxeterEigenspacePullbackR29.normal D P xi
local notation "A" => G2CoxeterEigenspacePullbackR29.exceptionalOperator D P xi
local notation "rhoO" => IntegralReduction.baseChange (k := Ω) (rho)

def normalizedOperator : (Module.End Ω (Ω ⊗[Kv] V))ˣ :=
  ScalarNormalizedBaseChangeR29.normalized
    (normalizingScalar f r (Units.map j.toMonoidHom alpha)) (A)

include hrsq halpha horder in
theorem normalizedOperator_period :
    normalizedOperator D P xi r j alpha ^ orderOf phi = 1 := by
  rw [horder]
  exact ScalarNormalizedBaseChangeR29.normalized_period
    (normalizingScalar f r (Units.map j.toMonoidHom alpha)) (A)
    (G2CoxeterEigenspacePullbackR29.eigenvalue f xi ^ (f + 1)) (2 * f)
    (G2CoxeterEigenspacePullbackR29.exceptionalOperator_power D P xi)
    (normalizingScalar_pow f r xi _ hrsq halpha)

theorem normalizedOperator_covariance (g : S) :
    (normalizedOperator D P xi r j alpha).val * (rhoO) g *
      (normalizedOperator D P xi r j alpha).inv = (rhoO) (phi g) :=
  ScalarNormalizedBaseChangeR29.normalized_covariance (rho) phi
    (normalizingScalar f r (Units.map j.toMonoidHom alpha)) (A)
    (G2CoxeterEigenspacePullbackR29.exceptionalOperator_covariance D P xi) g

def upper : Representation Ω (Ambient phi) (Ω ⊗[Kv] V) :=
  CyclicAutomorphismRepresentationR14.representation phi (rhoO)
    (normalizedOperator D P xi r j alpha)
    (normalizedOperator_covariance D P xi r j alpha)
    (normalizedOperator_period D P xi r hrsq j alpha halpha horder)

theorem upper_inl (g : S) :
    upper D P xi r hrsq j alpha halpha horder (SemidirectProduct.inl g) = (rhoO) g :=
  CyclicAutomorphismRepresentationR14.representation_inl _ _ _ _ _ g

include halpha in
theorem root_power_fixed (tau : Ω ≃ₐ[Kv] Ω) :
    LocalCyclotomicRestrictionR29.localRestriction j tau
      ((alpha : cyclotomicClosure) ^ (2 * f)) = (alpha : cyclotomicClosure) ^ (2 * f) := by
  apply j.injective
  change j (LocalCyclotomicRestrictionR29.localRestriction j tau
    ((alpha : cyclotomicClosure) ^ (2 * f))) = j ((alpha : cyclotomicClosure) ^ (2 * f))
  rw [LocalCyclotomicRestrictionR29.localRestriction_commutes]
  have ha : j ((alpha : cyclotomicClosure) ^ (2 * f)) =
      algebraMap Kv Ω ((xi : Kv) ^ (f + 1)) := by
    simpa only [map_pow, Units.val_pow_eq_pow_val, Units.coe_map] using! congrArg Units.val halpha
  rw [ha, tau.commutes]

def localLine (tau : Ω ≃ₐ[Kv] Ω) : Ambient phi ⧸ normal phi →* cyclotomicClosureˣ :=
  SameRootCyclotomicLineR29.quotientLine (generator_spans phi) (2 * f)
    ((generator_order phi).trans horder) alpha
    (LocalCyclotomicRestrictionR29.localRestriction j tau)
    (root_power_fixed xi j alpha halpha tau)

theorem localLine_generator (tau : Ω ≃ₐ[Kv] Ω) :
    localLine xi j alpha halpha horder tau (generator phi) =
      CyclotomicKummerCocycle.ratio alpha
        (LocalCyclotomicRestrictionR29.localRestriction j tau) :=
  SameRootCyclotomicLineR29.quotientLine_generator _ _ _ _ _ _

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem upper_coefficient_return (tau : Ω ≃ₐ[Kv] Ω) (a : Ambient phi) :
    tau ((upper D P xi r hrsq j alpha halpha horder).character a) =
      j (localLine xi j alpha halpha horder tau (QuotientGroup.mk' (normal phi) a) :
        cyclotomicClosure) * (upper D P xi r hrsq j alpha halpha horder).character a := by
  let E := upper D P xi r hrsq j alpha halpha horder
  let ell := localLine xi j alpha halpha horder tau
  let nu := (Units.map j.toMonoidHom).comp ell
  let C := normalizedOperator D P xi r j alpha
  letI : RingHomInvPair tau.toRingEquiv.toRingHom tau.toRingEquiv.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv tau.toRingEquiv
  letI : RingHomInvPair tau.toRingEquiv.symm.toRingHom tau.toRingEquiv.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm tau.toRingEquiv
  let T : (Ω ⊗[Kv] V) ≃ₛₗ[tau.toRingEquiv.toRingHom] (Ω ⊗[Kv] V) :=
    ScalarNormalizedBaseChangeR29.coefficientEquiv tau
  have hgen : (nu (generator phi) : Ω) = tau (j (alpha : cyclotomicClosure)) /
      j (alpha : cyclotomicClosure) := by
    change j (ell (generator phi) : cyclotomicClosure) = _
    rw [localLine_generator, CyclotomicKummerCocycle.ratio_val,
      LocalCyclotomicRestrictionR29.localRestriction_ratio]
  have hC (x : Ω ⊗[Kv] V) : T (C.val x) = (nu (generator phi) : Ω) • C.val (T x) := by
    change ScalarNormalizedBaseChangeR29.coefficientEquiv tau
      ((ScalarNormalizedBaseChangeR29.normalized _ _).val x) = _
    rw [ScalarNormalizedBaseChangeR29.coefficientEquiv_normalized,
      normalizingScalar_ratio, hgen]
    rfl
  have hE (a : Ambient phi) (x : Ω ⊗[Kv] V) :
      T (E a x) = (nu (QuotientGroup.mk' (normal phi) a) : Ω) • E a (T x) :=
    CyclicAutomorphismRepresentationR14.representation_semilinear_return
      phi (rhoO) C (normalizedOperator_covariance D P xi r j alpha)
      (normalizedOperator_period D P xi r hrsq j alpha halpha horder)
      tau.toRingEquiv T nu
      (ScalarNormalizedBaseChangeR29.coefficientEquiv_representation tau (rho)) hC a x
  have ht := SemilinearCharacterTransportR22.trace_transport tau.toRingEquiv T (E a)
    ((nu (QuotientGroup.mk' (normal phi) a) : Ω) • E a) (hE a)
  rw [map_smul, smul_eq_mul] at ht
  exact ht.symm

variable [Finite (fixed sigma (2 * f))] (chi : Irr (fixed sigma (2 * f)))

/-- Precise cited attachment to the SAME local Hc2 eigenkernel and original
G2[xi] character. Its authentic geometry, local model and root-label convention
are retained in the source registration. This predicate has no inhabitant. -/
def TraceRecognition : Prop := ∀ g : S, j (chi.closureValue g) = (rhoO).character g

variable (htrace : TraceRecognition D P xi j chi)
include htrace

theorem normal_trace (n : normal phi) :
    j ((normalCharacter phi chi).closureValue n) =
      (upper D P xi r hrsq j alpha halpha horder).character n := by
  obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
  have hc : (normalCharacter phi chi).closureValue (normalEquiv phi g) = chi.closureValue g := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, normalCharacter_apply, MulEquiv.symm_apply_apply]
  rw [hc]
  change j (chi.closureValue g) = LinearMap.trace Ω _
    (upper D P xi r hrsq j alpha halpha horder (SemidirectProduct.inl g))
  rw [upper_inl]
  exact htrace g

include r hrsq alpha halpha horder in
theorem original_invariant (g : S) : chi (phi g) = chi g := by
  have hn := normal_trace D P xi r hrsq j alpha halpha horder chi htrace
  have he : (normalCharacter phi chi).closureValue
      (conjugationAction (normal phi) (CyclicAutomorphismRepresentationR14.generatorElement phi)
        (normalEquiv phi g)) = (normalCharacter phi chi).closureValue (normalEquiv phi g) := by
    apply j.injective
    change j ((normalCharacter phi chi).closureValue
      (conjugationAction (normal phi) (CyclicAutomorphismRepresentationR14.generatorElement phi)
        (normalEquiv phi g))) = j ((normalCharacter phi chi).closureValue (normalEquiv phi g))
    rw [hn, hn]
    exact Representation.char_conj _ _ _
  have hc := congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
  simpa only [Irr.closureValue_coe, CyclicAutomorphismRepresentationR14.generatorElement,
    conjugation_generator, normalCharacter_apply, MulEquiv.symm_apply_apply] using hc

theorem normal_fixed (tau : Ω ≃ₐ[Kv] Ω) (n : normal phi) :
    LocalCyclotomicRestrictionR29.localRestriction j tau
      ((normalCharacter phi chi).closureValue n) = (normalCharacter phi chi).closureValue n := by
  obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
  have hc : (normalCharacter phi chi).closureValue (normalEquiv phi g) = chi.closureValue g := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, normalCharacter_apply, MulEquiv.symm_apply_apply]
  rw [hc]
  apply j.injective
  change j (LocalCyclotomicRestrictionR29.localRestriction j tau (chi.closureValue g)) =
    j (chi.closureValue g)
  rw [LocalCyclotomicRestrictionR29.localRestriction_commutes, htrace g]
  change tau (LinearMap.trace Ω _ (((rho) g).baseChange Ω)) =
    LinearMap.trace Ω _ (((rho) g).baseChange Ω)
  rw [LinearMap.trace_baseChange, tau.commutes]

include r hrsq in
/-- One actual extension is fixed before every local coefficient automorphism.
The prescribed root determines the line on the original quotient of order 2f. -/
theorem exists_local_extension
    (hvirtual : CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) Ω j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi)) :
    ∃ Y : CharacterExtensions (normal phi) (normalCharacter phi chi),
      ∀ tau : Ω ≃ₐ[Kv] Ω,
        Irr.galoisConjugate hA (LocalCyclotomicRestrictionR29.localRestriction j tau) Y.val =
          Y.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine
            (localLine xi j alpha halpha horder tau)).comp (QuotientGroup.mk' (normal phi))) := by
  let E := upper D P xi r hrsq j alpha halpha horder
  let e := (Module.finBasis Ω (Ω ⊗[Kv] V)).equivFun
  let Ecoord : Representation Ω (Ambient phi) (Fin (Module.finrank Ω (Ω ⊗[Kv] V)) → Ω) :=
    (e.conjAlgEquiv Ω).toMonoidHom.comp E
  obtain ⟨beta, hbeta⟩ := hvirtual.2 _ Ecoord
  have hb (a : Ambient phi) : j (VirtualCharacter.closureCharacter beta a) = E.character a := by
    rw [hbeta]
    change LinearMap.trace Ω _ (e.conj (E a)) = LinearMap.trace Ω _ (E a)
    exact LinearMap.trace_conj' (E a) e
  let Gamma := (LocalCyclotomicRestrictionR29.localRestriction (Kv := Kv) j).range
  have hf (tau : Gamma) : tau.val ((alpha : cyclotomicClosure) ^ (2 * f)) =
      (alpha : cyclotomicClosure) ^ (2 * f) := by
    obtain ⟨s, hs⟩ := tau.property
    rw [← hs]
    exact root_power_fixed xi j alpha halpha s
  let ell (tau : Gamma) : Ambient phi ⧸ normal phi →* cyclotomicClosureˣ :=
    SameRootCyclotomicLineR29.quotientLine (generator_spans phi) (2 * f)
      ((generator_order phi).trans horder) alpha tau.val (hf tau)
  have hres (n : normal phi) : VirtualCharacter.character beta n = (1 : ℂ) * normalCharacter phi chi n := by
    have he : VirtualCharacter.closureCharacter beta n = (normalCharacter phi chi).closureValue n :=
      j.injective ((hb n).trans (normal_trace D P xi r hrsq j alpha halpha horder chi htrace n).symm)
    simpa only [VirtualCharacter.closureCharacter_coe, Irr.closureValue_coe, one_mul] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
  have hfixed (tau : Gamma) : Irr.galoisConjugate hN tau.val (normalCharacter phi chi) =
      normalCharacter phi chi := by
    obtain ⟨s, hs⟩ := tau.property
    ext n
    rw [Irr.galoisConjugate_apply, ← hs, normal_fixed D P xi j chi htrace s n,
      Irr.closureValue_coe]
  have hreturn (tau : Gamma) : VirtualCharacter.galois hA tau.val beta =
      VirtualCharacter.twist beta ((CuspidalSignedVirtualBridgeR29.complexLine (ell tau)).comp
        (QuotientGroup.mk' (normal phi))) := by
    obtain ⟨s, hs⟩ := tau.property
    have he : ell tau = localLine xi j alpha halpha horder s := by
      dsimp [ell, localLine]
      congr 1
      exact hs.symm
    have ht := CuspidalSignedVirtualBridgeR29.galois_return j (fun _ : Unit => (1 : ℤ))
      (fun _ => beta) (fun _ => E.character) (fun _ a => hb a) hA s.toRingEquiv tau.val
      (fun z => (LocalCyclotomicRestrictionR29.localRestriction_commutes j s z).symm.trans
        (congrArg (fun t => j (t z)) hs))
      ((ell tau).comp (QuotientGroup.mk' (normal phi))) (fun _ a => by
        rw [he]
        exact upper_coefficient_return D P xi r hrsq j alpha halpha horder s a)
    simpa only [CuspidalSignedVirtualBridgeR29.signedSum, Finset.univ_unique,
      Finset.sum_singleton, one_zsmul, CuspidalSignedVirtualBridgeR29.complexLine,
      MonoidHom.comp_assoc] using ht
  obtain ⟨Y, hY⟩ := CyclicCoprimeVirtualExtensionR11.exists_extension (normal phi)
    (normalCharacter phi chi) hA hN hQ
    (normalCharacter_invariant phi chi (original_invariant D P xi r hrsq j alpha halpha horder chi htrace))
    Gamma hfixed beta 1 (by simpa only [Int.cast_one] using hres) (by simp) (fun tau => CuspidalSignedVirtualBridgeR29.complexLine (ell tau)) hreturn
  refine ⟨Y, ?_⟩
  intro tau
  exact hY ⟨LocalCyclotomicRestrictionR29.localRestriction j tau, ⟨tau, rfl⟩⟩

end Feit.G2CoxeterLocalUpperR29
