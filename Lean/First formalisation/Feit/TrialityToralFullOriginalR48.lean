import Feit.TrialityToralOriginalMatchedR48
import Feit.TrialitySelectedActorAtR48

/-! Original T5 on its literal selected cyclic ambient. Existing original
recognition derives the full stabilizer and trivial centralizer; the same
nonsplit torus source constructs the pair. The final realization preserves
the source-built lower model and exact theta field. The unused stronger
coordinate display remains retained separately as WORK. thetaLower names the
exact original lower pullback (equality is instantiable by rfl); no alternate
lower character or outcome premise is added. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityToralFullOriginalR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45 CoprimeMultiplicitySourceGeometryR2
open TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalConclusionR44 TrialityOriginalFullRealizationR48
open CyclicAutomorphismAmbient
attribute [local irreducible] TrialityOriginalFullRealizationR48.selectedPower
attribute [local irreducible] TrialityOriginalFullRealizationR48.originalCharacter

theorem original_toral_full_stabilizer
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
    (j : B) (hinverter : ∀ t : T, conjugationAction T j t=t⁻¹)
    (hpi : originalProjection (CyclicAutomorphismAmbient.normal psi) B j=1)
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
    (hinner : ∀ x : (CyclicAutomorphismAmbient.normal psi),
      R (fun t => theta.closureValue (conjugationAction T j t)) x=
        R theta.closureValue
          (originalInverter (CyclicAutomorphismAmbient.normal psi) B j hpi*x*(originalInverter (CyclicAutomorphismAmbient.normal psi) B j hpi)⁻¹))
    (hcomp : Em.IsComplement' E3) (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ (originalLower B T theta)<(CyclicAutomorphismAmbient.normal psi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  subst thetaLower
  obtain ⟨P,hP,hfield⟩ := TrialityToralOriginalMatchedR48.original_toral_matched_from_finite_levi
    (CyclicAutomorphismAmbient.normal psi) B T theta hintersection hcover (originalCharacter psi chi) E3 Em u huH m hperiod horder hgen D
    (TrialitySelectedActorAtR48.invariant phi chi psi hpsi) j hinverter hpi hodd hoddE3 R degreeSign hchi hGalois
    hinner hcomp hproper
    (TrialitySelectedActorAtR48.centralizer phi f recognition chi psi hpsi)
  let Q := TrialitySelectedActorAtR48.realization phi f recognition chi psi hpsi (originalLower B T theta) P
  exact ⟨Q,hfield⟩

#check original_toral_full_stabilizer
end Feit.TrialityToralFullOriginalR48
