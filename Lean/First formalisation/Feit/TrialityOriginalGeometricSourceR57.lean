import Feit.TrialityOriginalRadicalQuotientActionR57
import Feit.TrialityOriginalChosenSchemeR51
import Feit.TrialityOriginalCoprimeOpaqueSourceR51
import Feit.TrialityOriginalFixingRootSelectorR51
import Feit.AffineSchemeInjectiveImageR8
import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.HomogeneousQuotientOrbitR8
import Feit.HomogeneousLangFiniteTypeR8

/-! Direct source application on the SAME enriched original packet.
The actual product radical and positive skew image determine the quotients
and orbit once. Their scheme actions and rational-point equations are derived;
no independent SchemeData or equality with the older chosen packet is assumed.
The original affine image, quotient/orbit background and the exact ordinary
and radical cohomology comparisons remain precise source applications.
Only originalSource is public; its private geometry is the literal context
of its normal comparison premise. No scheme inverse to Frobenius is used. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalGeometricSourceR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient CharacterExtensions VirtualFiberProduct
open TrialityCoprimeOriginalComplementR45 TrialityOriginalFullRealizationR48
open TrialityOriginalGeometricPacketR57 TrialityOriginalGeometricActionR57
open TrialityOriginalRadicalQuotientActionR57
open TrialityOriginalPrimarySchemeSourceR50 ClassicalCompactSupportInterfaceR8
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 (productMap)
open HomogeneousQuotientTranslationsR8 (Normalizes)

/-- Kernel transport along the same normalizing square, on explicit scheme carriers. -/
private theorem normalizer_kernel
    (k0 : Type) [Field k0]
    {G0 U0 : Grp (Over (Spec (CommRingCat.of k0)))}
    (j0 : U0 ⟶ G0) (a : Aut G0)
    (ha : a ∈ SchemeAutomorphismNormalizerR8.normalizer j0) :
    j0.hom.hom.left.ker=(j0 ≫ a.hom).hom.hom.left.ker := by
  obtain ⟨c,hc⟩ := (SchemeAutomorphismNormalizerR8.mem_normalizer j0 a).mp ha
  rw [hc]
  exact (Scheme.Hom.ker_comp_of_isIso c.hom.hom.hom.left j0.hom.hom.left).symm

private def oneLabelAction (B : Type*) [Group B] : MulAction B Unit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Private assembly of the same quotients and orbit on explicit small carriers.
The original constructor below supplies every argument from the same enriched d. -/
private def chosenSchemeOnCarriers
    (k0 : Type) [Field k0] [IsAlgClosed k0]
    [HasFiniteLimits (Over (Spec (CommRingCat.of k0)))]
    [HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k0))))]
    {A0 : Type} [Group A0] (N0 B0 : Subgroup A0) [N0.Normal]
    (P0 U0 : Grp (Over (Spec (CommRingCat.of k0)))) (inc0 : U0 ⟶ P0)
    (F0 : End P0) (ambient0 : B0 →* Aut P0)
    (hnormal0 : ∀ b, ambient0 b ∈ SchemeAutomorphismNormalizerR8.normalizer inc0)
    (hcomm0 : ∀ b, (ambient0 b).hom ≫ F0=F0 ≫ (ambient0 b).hom)
    (hPft0 : LocallyOfFiniteType P0.X.hom) (hPqc0 : QuasiCompact P0.X.hom)
    (hPaff0 : IsAffine P0.X.left) (hPred0 : IsReduced P0.X.left)
    (hUft0 : LocallyOfFiniteType U0.X.hom) (hUqc0 : QuasiCompact U0.X.hom)
    (hclosed0 : IsClosedImmersion inc0.hom.hom.left)
    (V0 : Grp (Over (Spec (CommRingCat.of k0)))) (j0 : V0 ⟶ P0)
    (hj0 : IsClosedImmersion j0.hom.hom.left) (q0 : U0 ⟶ V0)
    (hsquare0 : q0 ≫ j0=inc0 ≫ F0)
    (hinjective0 : Function.Injective q0.hom.hom.left.appTop)
    (hquotient0 : AlgebraicHomogeneousQuotientStatementR8.Statement k0)
    (horbit0 : ReducedOrbitImmersionInputR8.Statement k0)
    (point0 : N0 →* (base k0 ⟶ P0.X))
    (hcov0 : ∀ b n, point0 n ≫ (ambient0 b).hom.hom.hom=
      point0 (SkewLeviFiberProduct.action N0 B0 b n))
    (hfixed0 : ∀ n, point0 n ≫ F0.hom.hom=point0 n)
    (hinner0 : ∀ n : (N0 ⊓ B0 : Subgroup A0),
      (ambient0 (Subgroup.inclusion inf_le_right n)).hom.hom.hom=
        SchemeGroupTranslationsR8.translate k0 P0
          (point0 (Subgroup.inclusion inf_le_left n))
          (point0 (Subgroup.inclusion inf_le_left n))) : SchemeData k0 N0 B0 := by
  classical
  letI : LocallyOfFiniteType (P0).X.hom := hPft0
  letI : QuasiCompact (P0).X.hom := hPqc0
  letI : IsAffine (P0).X.left := hPaff0
  letI : IsClosedImmersion j0.hom.hom.left := hj0
  have hVft : LocallyOfFiniteType V0.X.hom := by
    rw [←j0.hom.hom.w]
    infer_instance
  have hVqc : QuasiCompact V0.X.hom := by
    rw [←j0.hom.hom.w]
    infer_instance
  have hImage : (inc0 ≫ F0).hom.hom.left.ker=j0.hom.hom.left.ker := by
    rw [←hsquare0]
    exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective
      q0.hom.hom.left j0.hom.hom.left hinjective0
  let Q := Classical.choice (hquotient0 P0 U0 inc0 hPft0 hPqc0 hPaff0 hUft0 hUqc0 hclosed0)
  let R := Classical.choice (hquotient0 P0 V0 j0 hPft0 hPqc0 hPaff0 hVft hVqc hj0)
  let W := HomogeneousQuotientOrbitR8.intersectionQuotient k0 inc0 j0 hclosed0 hj0
    hPft0 hPqc0 hPaff0 hquotient0
  let orbit := HomogeneousQuotientOrbitR8.canonicalOrbit k0 inc0 j0 hclosed0 hj0
    hPft0 hPqc0 hPaff0 hquotient0 Q R
  have horbit : W.quotientMap ≫ orbit=prod.lift Q.quotientMap R.quotientMap :=
    HomogeneousQuotientOrbitR8.canonicalOrbit_square k0 inc0 j0 hclosed0 hj0
      hPft0 hPqc0 hPaff0 hquotient0 Q R
  let factor := HomogeneousQuotientOrbitR8.canonicalFactor k0 inc0 j0 hclosed0 hj0
    hPft0 hPqc0 hPaff0 hquotient0 Q R hPred0 horbit0
  let D0 : E6O7AlgebraicSeriesPairR45.LeviImages k0 P0 (X:=Unit) := {
    group := fun _=>U0
    inclusion := fun _=>inc0
    closed := fun _=>hclosed0
    faithful := fun _ _ _=>Subsingleton.elim _ _ }
  letI : MulAction B0 Unit := oneLabelAction B0
  have himage : ∀ (b : B0) (x : Unit),
      (D0.inclusion (b • x)).hom.hom.left.ker=
        (D0.inclusion x ≫ (ambient0 b).hom).hom.hom.left.ker := by
    intro b x
    change (inc0).hom.hom.left.ker=(inc0 ≫ (ambient0 b).hom).hom.hom.left.ker
    exact normalizer_kernel k0 inc0 (ambient0 b)
      (hnormal0 b)
  let step := TrialityOriginalChosenSchemeR51.imageStep k0 inc0 F0 j0 hImage
  have hstep : inc0 ≫ F0=step ≫ j0 :=
    TrialityOriginalChosenSchemeR51.imageStep_square k0 inc0 F0 j0 hImage
  exact TrialityOriginalChosenSchemeR51.originalChosenScheme
    (A := A0) (X := Unit) k0 N0 B0 P0 D0 ambient0
    himage Unit.unit (fun _=>rfl) F0 hcomm0 j0 hImage
    Q R W orbit horbit
    (HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType k0 Q R F0 step hstep orbit
      W.quotient_locallyOfFiniteType)
    (HomogeneousLangFiniteTypeR8.locus_quasiCompact k0 Q R F0 step hstep orbit
      W.quotient_quasiCompact)
    (HomogeneousLangFiniteTypeR8.locus_closedDiagonal k0 Q R F0 step hstep orbit factor)
    point0 hcov0
    hfixed0 hinner0

variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i=i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma^m=F}
  {hDomainG : FiniteModelSteinbergR11.Domain K k G sigma}
  [Fintype (fixedPoints k F)] [Finite (fixedPoints k FL)]
  {H : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG))}
  {theta : Irr (fixedPoints k FL)}
  (d : OriginalGeometricData k G L i sigma F FL tauL hFL y0
    (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
    H theta m)

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {U : Grp (Over (Spec (CommRingCat.of k)))} (iU : U ⟶ G)
  (hsquare : tauL ≫ i=i ≫ (innerEnd k G y0.val*sigma))
  (hLeviNormalizes : ∀ l : base k ⟶ L.X,
    ∃ c : Aut U, Normalizes k (i:=iU) (pointMap k i l) c.hom)

local notation "a0" => fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
local notation "N" => normal a0
local notation "E" => (⊤ : Subgroup (Ambient a0 ⧸ N))
local notation "S0" => actualNormal N E
local notation "T0" => actualTorus N H E
local notation "C0" => complement N E d.data.upper
local notation "alpha" => TrialityCoprimeOriginalComplementR45.action N E d.data.upper
local notation "bm" => TrialityCoprimeOriginalLowerR47.lowerAction N H E d.data.upper d.data.upper_mem
local notation "hbm" => TrialityCoprimeOriginalLowerR47.lowerAction_val N H E d.data.upper d.data.upper_mem
local notation "RN" => EvenDOriginalAmbientFibreR44.normal alpha
local notation "RH" => EvenDOriginalAmbientFibreR44.lower alpha T0 bm hbm
local notation "PG" => product G (m-1+1)
local notation "PU" => product U (m-1+1)
local notation "iprod" => productMap iU (m-1+1)
local notation "e0" => point (hroot:=hroot) d
local notation "act" => actor (hroot:=hroot) d
local notation "Phi" => SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G)
  (correctedEnd (hroot:=hroot) d) (m-1+1)
local notation "ambient" => lowerAmbient (hroot:=hroot) d

local instance rawFinite : Finite (S0 ⋊[alpha] C0) :=
  Finite.of_equiv (S0 × C0) SemidirectProduct.equivProd.symm

private def originalPoints : RN →* (base k ⟶ (PG).X) :=
  (e0).comp (EvenDOriginalAmbientFibreR44.normalEquiv alpha).symm.toMonoidHom

private theorem original_covariance (b : RH) (n : RN) :
    originalPoints (hroot:=hroot) d n ≫ (ambient b).hom.hom.hom=
      originalPoints (hroot:=hroot) d (SkewLeviFiberProduct.action RN RH b n) := by
  change e0 n.val.left ≫
    (TrialityOriginalPrimaryAmbientR51.ambientAction k PG alpha e0 act
      (point_covariance (hroot:=hroot) d) b.val).hom.hom.hom=
    e0 ((b.val*n.val*b.val⁻¹).left)
  have hn : n.val=SemidirectProduct.inl n.val.left :=
    SemidirectProduct.ext rfl n.property
  have hc := TrialityOriginalPrimaryAmbientR51.ambient_conjugation k PG alpha e0 act
    (point_covariance (hroot:=hroot) d) b.val n.val.left
  exact hc.trans (congrArg
    (fun v : S0 ⋊[alpha] C0 => e0 ((b.val*v*b.val⁻¹).left)) hn.symm)

private theorem original_fixed (n : RN) :
    originalPoints (hroot:=hroot) d n ≫ (Phi).hom.hom=originalPoints (hroot:=hroot) d n :=
  point_fixed (hroot:=hroot) d n.val.left

private theorem original_commutes (b : RH) :
    (ambient b).hom ≫ Phi=Phi ≫ (ambient b).hom :=
  TrialityOriginalPrimaryAmbientR51.ambient_commutes k PG alpha e0 act
    (point_covariance (hroot:=hroot) d) Phi
    (point_fixed (hroot:=hroot) d) (actor_commutes (hroot:=hroot) d) b.val

private theorem original_inner (n : (RN ⊓ RH : Subgroup (S0 ⋊[alpha] C0))) :
    (ambient (Subgroup.inclusion inf_le_right n)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate k PG
        (originalPoints (hroot:=hroot) d (Subgroup.inclusion inf_le_left n))
        (originalPoints (hroot:=hroot) d (Subgroup.inclusion inf_le_left n)) :=
  TrialityOriginalPrimaryAmbientR51.ambient_inner k PG alpha e0 act
    (point_covariance (hroot:=hroot) d) n.val n.property.1

/-- Private same-object construction, used literally in the public comparison. -/
private def chosenScheme
    (hiU : IsClosedImmersion iU.hom.hom.left)
    (hGft : LocallyOfFiniteType G.X.hom) (hGqc : QuasiCompact G.X.hom)
    (hGaff : IsAffine G.X.left) (hPred : IsReduced (PG).X.left)
    (V : Grp (Over (Spec (CommRingCat.of k)))) (j : V ⟶ PG)
    (hj : IsClosedImmersion j.hom.hom.left) (qImage : PU ⟶ V)
    (hImageSquare : qImage ≫ j=iprod ≫ Phi)
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k) : SchemeData k RN RH := by
  classical
  letI : LocallyOfFiniteType G.X.hom := hGft
  letI : QuasiCompact G.X.hom := hGqc
  letI : IsClosedImmersion iU.hom.hom.left := hiU
  have hUft : LocallyOfFiniteType U.X.hom := by
    rw [←iU.hom.hom.w]
    infer_instance
  have hUqc : QuasiCompact U.X.hom := by
    rw [←iU.hom.hom.w]
    infer_instance
  have hPft : LocallyOfFiniteType (PG).X.hom :=
    GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType k (Fin (m-1+1))
      (fun _=>G) (fun _=>hGft)
  have hPqc : QuasiCompact (PG).X.hom :=
    GroupSchemeFiniteProductGeometryR8.quasiCompact k (Fin (m-1+1))
      (fun _=>G) (fun _=>hGqc)
  have hPaff : IsAffine (PG).X.left :=
    GroupSchemeFiniteProductGeometryR8.isAffine k (Fin (m-1+1))
      (fun _=>G) (fun _=>hGaff)
  have hPUft : LocallyOfFiniteType (PU).X.hom :=
    GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType k (Fin (m-1+1))
      (fun _=>U) (fun _=>hUft)
  have hPUqc : QuasiCompact (PU).X.hom :=
    GroupSchemeFiniteProductGeometryR8.quasiCompact k (Fin (m-1+1))
      (fun _=>U) (fun _=>hUqc)
  have hiprod : IsClosedImmersion (iprod).hom.hom.left :=
    GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion k (Fin (m-1+1))
      (fun _=>G) (fun _=>U) (fun _=>iU) (fun _=>hiU)
  exact chosenSchemeOnCarriers k (A0 := S0 ⋊[alpha] C0) RN RH PG PU iprod Phi ambient
    (lowerAmbient_normalizes (hroot:=hroot) d iU hsquare hLeviNormalizes)
    (original_commutes (hroot:=hroot) d)
    hPft hPqc hPaff hPred hPUft hPUqc hiprod
    V j hj qImage hImageSquare hImageInjective hQuotient hOrbit
    (originalPoints (hroot:=hroot) d) (original_covariance (hroot:=hroot) d)
    (original_fixed (hroot:=hroot) d) (original_inner (hroot:=hroot) d)

/-- Direct original coprime Source on the retained geometric packet.
S6/S7 are stated on the exact private locus and the same chosen theta. -/
def originalSource
    (hiU : IsClosedImmersion iU.hom.hom.left)
    (hGft : LocallyOfFiniteType G.X.hom) (hGqc : QuasiCompact G.X.hom)
    (hGaff : IsAffine G.X.left) (hPred : IsReduced (PG).X.left)
    (V : Grp (Over (Spec (CommRingCat.of k)))) (j : V ⟶ PG)
    (hj : IsClosedImmersion j.hom.hom.left) (qImage : PU ⟶ V)
    (hImageSquare : qImage ≫ j=iprod ≫ Phi)
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (phi : MulAut (fixedPoints k F)) (chi : Irr (fixedPoints k F))
    (hsub : Subgroup.zpowers a0=Subgroup.zpowers (phi^selectedPower phi chi))
    (series : Set (Irr (fixedPoints k FL))) (htheta : theta∈series)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure)) (sign : ℕ)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hGalois : ∀ (gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun l=>gamma (theta.closureValue l)) n=gamma (R theta.closureValue n))
    {p : ℕ} [CharP k p] :
    let Dm := chosenScheme (hroot:=hroot) d iU hsquare hLeviNormalizes hiU
      hGft hGqc hGaff hPred V j hj qImage hImageSquare hImageInjective hQuotient hOrbit
    ∀ (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (skew : TrialityOriginalSkewSourceR50.SkewData k RN (Subgroup.subgroupOf RN RH))
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : ∀ beta∈TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E d.data.upper d.data.upper_mem d.data.lower series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=TrialityOriginalCoprimeSourceR50.ordinary
          a0 H E d.data.upper d.data.upper_mem d.data.lower R beta)
    (hRadical : ∀ beta∈TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E d.data.upper d.data.upper_mem d.data.lower series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (geometry RN RH Dm) ell
          (TrialityOriginalNormalDLR50.originalTranslation RN RH Dm))
        (beta : _ → ℂ)=fun n=>(-1 : ℂ)^shift*FiniteBimoduleContractionR8.contract
          (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
            (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
          (beta : _ → ℂ) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J),
    TrialityFiniteLeviOriginalLocalR48.Source
      («N»:=N) (H:=H) («E»:=E) (u:=d.data.upper) (huH:=d.data.upper_mem)
      (k:=k) (p:=p) (chi:=originalCharacter a0 chi)
      (theta:=pullbackIrr d.data.lower theta) := by
  intro Dm C ell hp hInt skew hSupport hIso hOrdinary hRadical hBrauer
  have ha0 : a0=a0^selectedPower a0 chi := by
    rw [TrialityOriginalFixingRootSelectorR51.original_fixed_step_one phi a0 chi hsub,pow_one]
  exact TrialityOriginalCoprimeOpaqueSourceR51.originalSource
    a0 H E d.data.upper d.data.upper_mem d.data.lower a0 chi ha0 theta series htheta
    R sign heq hGalois d.data.lower_invariant Dm C ell hp hInt skew hSupport hIso
    hOrdinary hRadical hBrauer

end Feit.TrialityOriginalGeometricSourceR57
