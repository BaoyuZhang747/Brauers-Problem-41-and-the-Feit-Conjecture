import Feit.TrialityToralFullOriginalR48
import Feit.TrialityTorusOriginalInverterR44

/-! Original T5: the retained Lang theorem produces an inverter of the SAME
geometric torus in the actual fixed group. Its full geometric inversion gives
membership in the geometric normalizer; the original normal inclusion gives
trivial outer projection. The restriction to the finite torus is derived via
its literal coordinates. No identification of a geometric normalizer with
the normalizer of finite torus points, no order-two representative and no
primary splitting is used. Uniform ordinary DL covariance is evaluated at
the internally constructed SAME j before calling the checked full endpoint. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityToralOriginalInverterMatchedR50
open CharacterExtensions TrialityCoprimeOriginalComplementR45 CoprimeMultiplicitySourceGeometryR2
open TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalConclusionR44 TrialityOriginalFullRealizationR48
open CyclicAutomorphismAmbient
open scoped IsMulCommutative

theorem original_inverter_coordinates
    {S : Type} [Group S] [Finite S] (psi : MulAut S)
    {G : Type*} [Group G] (F : G →* G)
    (eFixed : S ≃* SkewFixedPoints.fixedSubgroup F)
    (TT : Subgroup G) [IsMulCommutative TT] (FT : TT →* TT)
    (hFT : ∀ t : TT, (FT t : G)=F (t : G))
    (n : G) (hdisplacement : n⁻¹*F n∈TT)
    (hinversion : ∀ t : TT, n*(t : G)*n⁻¹=(t : G)⁻¹)
    (hLang : Function.Surjective (fun t : TT => t⁻¹*FT t))
    (B : Subgroup (Ambient psi)) (T : Subgroup B) [T.Normal]
    (hB : ∀ x : S, (SemidirectProduct.inl x : Ambient psi)∈B ↔
      (eFixed x : G)∈Subgroup.normalizer (TT : Set G))
    (hT : T.map B.subtype=
      (TT.comap ((SkewFixedPoints.fixedSubgroup F).subtype.comp eFixed.toMonoidHom)).map
        (SemidirectProduct.inl : S →* Ambient psi)) :
    ∃ j : B, (∀ t : T, conjugationAction T j t=t⁻¹) ∧
      originalProjection (normal psi) B j=1 := by
  obtain ⟨jG,hjG,hjFixed⟩ :=
    TrialityTorusOriginalInverterR44.exists_original_rational_torus_inverter
      F TT FT hFT n hdisplacement hinversion hLang
  let jS : S := eFixed.symm jG
  let jA : Ambient psi := SemidirectProduct.inl jS
  have hjNormalizer : (jG : G)∈Subgroup.normalizer (TT : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    apply le_antisymm
    · rintro x ⟨t,ht,rfl⟩
      change (jG : G)*t*(jG : G)⁻¹∈TT
      rw [hjG ⟨t,ht⟩]
      exact TT.inv_mem ht
    · intro t ht
      refine ⟨t⁻¹,TT.inv_mem ht,?_⟩
      change (jG : G)*t⁻¹*(jG : G)⁻¹=t
      simpa only [inv_inv] using hjG ⟨t⁻¹,TT.inv_mem ht⟩
  have hjB : jA∈B := by
    apply (hB jS).mpr
    simpa only [jS,eFixed.apply_symm_apply] using hjNormalizer
  let j : B := ⟨jA,hjB⟩
  refine ⟨j,?_,?_⟩
  · intro t
    have ht : ((t : B) : Ambient psi)∈T.map B.subtype := ⟨(t : B),t.property,rfl⟩
    rw [hT] at ht
    obtain ⟨x,hx,hxt⟩ := ht
    have hxG : (eFixed x : G)∈TT := hx
    have hxs : jS*x*jS⁻¹=x⁻¹ := by
      apply eFixed.injective
      simpa only [map_mul,map_inv,jS,eFixed.apply_symm_apply] using hjFixed (eFixed x) hxG
    apply Subtype.ext
    apply Subtype.ext
    change jA*((t : B) : Ambient psi)*jA⁻¹=(((t : B) : Ambient psi))⁻¹
    rw [←hxt]
    simpa only [map_mul,map_inv,jA] using
      congrArg (SemidirectProduct.inl : S →* Ambient psi) hxs
  · change QuotientGroup.mk' (normal psi) jA=1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (CyclicAutomorphismAmbient.normalEquiv psi jS).property

theorem original_toral_from_geometric_inverter
    {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (f : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
  (chi : Irr S) (psi : MulAut S) (hpsi : psi=phi ^ selectedPower phi chi)
    (B : Subgroup (CyclicAutomorphismAmbient.Ambient psi)) (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection (CyclicAutomorphismAmbient.normal psi) B).ker=T)
  (hcover : (CyclicAutomorphismAmbient.normal psi) ⊔ originalLower B T theta=⊤) (E3 Em : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi)))
    (thetaLower : Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) (originalLower B T theta))) (hthetaLower : thetaLower=(originalTheta (CyclicAutomorphismAmbient.normal psi) B T theta hintersection))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper (CyclicAutomorphismAmbient.normal psi) Em) (huH : (u : (CyclicAutomorphismAmbient.Ambient psi))∈(originalLower B T theta))
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=⊤)
    (D : TrialityFiniteLeviOriginalLocalR48.Source
      («N» := (CyclicAutomorphismAmbient.normal psi)) («H» := (originalLower B T theta)) (E := Em) (u := u) (huH := huH)
      (k := k) (p := p) (chi := (originalCharacter psi chi)) (theta := thetaLower))
    {G : Type*} [Group G] (F : G →* G)
    (eFixed : S ≃* SkewFixedPoints.fixedSubgroup F)
    (TT : Subgroup G) [IsMulCommutative TT] (FT : TT →* TT)
    (hFT : ∀ t : TT, (FT t : G)=F (t : G))
    (n : G) (hdisplacement : n⁻¹*F n∈TT)
    (hinversion : ∀ t : TT, n*(t : G)*n⁻¹=(t : G)⁻¹)
    (hLang : Function.Surjective (fun t : TT => t⁻¹*FT t))
    (hB : ∀ x : S, (SemidirectProduct.inl x : Ambient psi)∈B ↔
      (eFixed x : G)∈Subgroup.normalizer (TT : Set G))
    (hT : T.map B.subtype=
      (TT.comap ((SkewFixedPoints.fixedSubgroup F).subtype.comp eFixed.toMonoidHom)).map
        (SemidirectProduct.inl : S →* Ambient psi))
    [IsCyclic (primaryLower T theta (originalProjection (CyclicAutomorphismAmbient.normal psi) B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection (CyclicAutomorphismAmbient.normal psi) B) E3))]
    (hodd : Odd (Nat.card (primaryLower T theta (originalProjection (CyclicAutomorphismAmbient.normal psi) B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection (CyclicAutomorphismAmbient.normal psi) B) E3))))
    (hoddE3 : Odd (Nat.card E3))
    (R : (T → cyclotomicClosure) →ₗ[cyclotomicClosure] ((CyclicAutomorphismAmbient.normal psi) → cyclotomicClosure))
    (degreeSign : ℕ)
    (hchi : ∀ x, (originalCharacter psi chi) x=((-1 : cyclotomicClosure)^degreeSign*R theta.closureValue x : ℂ))
    (hGalois : ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : (CyclicAutomorphismAmbient.normal psi)),
      R (fun t => tau (theta.closureValue t)) x=tau (R theta.closureValue x))
    (hinner : ∀ (j : B) (hpi : originalProjection (normal psi) B j=1) (x : (CyclicAutomorphismAmbient.normal psi)),
      R (fun t => theta.closureValue (conjugationAction T j t)) x=
        R theta.closureValue
          (originalInverter (CyclicAutomorphismAmbient.normal psi) B j hpi*x*(originalInverter (CyclicAutomorphismAmbient.normal psi) B j hpi)⁻¹))
    (hcomp : Em.IsComplement' E3) (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ (originalLower B T theta)<(CyclicAutomorphismAmbient.normal psi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  obtain ⟨j,hj,hpi⟩ := original_inverter_coordinates psi F eFixed TT FT hFT
    n hdisplacement hinversion hLang B T hB hT
  exact TrialityToralFullOriginalR48.original_toral_full_stabilizer
    phi f recognition chi psi hpsi B T theta hintersection hcover E3 Em
    thetaLower hthetaLower u huH m hperiod horder hgen D j hj hpi
    hodd hoddE3 R degreeSign hchi hGalois (hinner j hpi) hcomp hproper

#check original_inverter_coordinates
#check original_toral_from_geometric_inverter
end Feit.TrialityToralOriginalInverterMatchedR50
