import Feit.TrialityBaseOriginalCasesR54
import Feit.TrialityToralPrimitiveApplicationR54

/-! Extend the immutable original-character dispatcher by the primitive toral
case. The complete original inverter/Lang/finite-Levi antecedents are stored;
the matched pair is constructed by the passed caller. Original case allocation
and universal-cover identification remain INTERNAL. Further primitive and
even-A2 branches are not yet included. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityToralOriginalCasesR54
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CharacterExtensions TrialityCoprimeOriginalComplementR45 CoprimeMultiplicitySourceGeometryR2
open TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44
open TrialityTorusOriginalConclusionR44 TrialityOriginalFullRealizationR48
open CyclicAutomorphismAmbient
open scoped IsMulCommutative

variable (baseField : Type) [Field baseField]
  (rootGroup : Grp (Over (Spec (CommRingCat.of baseField)))) (rootF : End rootGroup)
  [Fintype (fixedPoints baseField rootF)]

inductive RawCase (chi : Irr (fixedPoints baseField rootF)) : Prop where
  | previous (D : TrialityBaseOriginalCasesR54.RawCase baseField rootGroup rootF chi) : RawCase chi
  | toral
  (phi : MulAut (fixedPoints baseField rootF)) (f : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
  (psi : MulAut (fixedPoints baseField rootF)) (hpsi : psi=phi ^ selectedPower phi chi)
    (B : Subgroup (CyclicAutomorphismAmbient.Ambient psi)) (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection (CyclicAutomorphismAmbient.normal psi) B).ker=T)
  (hcover : (CyclicAutomorphismAmbient.normal psi) ⊔ originalLower B T theta=⊤) (E3 Em : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi)))
    (thetaLower : Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) (originalLower B T theta))) (hthetaLower : thetaLower=(originalTheta (CyclicAutomorphismAmbient.normal psi) B T theta hintersection))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper (CyclicAutomorphismAmbient.normal psi) Em) (huH : (u : (CyclicAutomorphismAmbient.Ambient psi))∈(originalLower B T theta))
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=⊤)
    {Lc : Type} [Group Lc] [Finite Lc]
    (eLower : (normal psi).subgroupOf (originalLower B T theta) ≃* Lc)
    (rawTheta : Irr Lc) (hRawTheta : VirtualFiberProduct.pullbackIrr eLower rawTheta = thetaLower)
    (raw : TrialityCoprimePrimitiveContextR54.Context
      psi (originalLower B T theta) Em u huH eLower (k := k) (p := p)
      phi chi hpsi rawTheta)
    {G : Type} [Group G] (F : G →* G)
    (eFixed : (fixedPoints baseField rootF) ≃* SkewFixedPoints.fixedSubgroup F)
    (TT : Subgroup G) [IsMulCommutative TT] (FT : TT →* TT)
    (hFT : ∀ t : TT, (FT t : G)=F (t : G))
    (n : G) (hdisplacement : n⁻¹*F n∈TT)
    (hinversion : ∀ t : TT, n*(t : G)*n⁻¹=(t : G)⁻¹)
    (hLang : Function.Surjective (fun t : TT => t⁻¹*FT t))
    (hB : ∀ x : (fixedPoints baseField rootF), (SemidirectProduct.inl x : Ambient psi)∈B ↔
      (eFixed x : G)∈Subgroup.normalizer (TT : Set G))
    (hT : T.map B.subtype=
      (TT.comap ((SkewFixedPoints.fixedSubgroup F).subtype.comp eFixed.toMonoidHom)).map
        (SemidirectProduct.inl : (fixedPoints baseField rootF) →* Ambient psi))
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
    (hcomp : Em.IsComplement' E3) (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ (originalLower B T theta)<(CyclicAutomorphismAmbient.normal psi)) : RawCase chi

theorem full_stabilizer (chi : Irr (fixedPoints baseField rootF))
    (D : RawCase baseField rootGroup rootF chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints baseField rootF)
      chi.realization (characterStabilizer chi)) := by
  cases D with
  | previous D => exact TrialityBaseOriginalCasesR54.full_stabilizer baseField rootGroup rootF chi D
  | toral phi f recognition psi hpsi B T theta hintersection hcover E3 Em thetaLower hthetaLower u huH m hperiod horder hgen eLower rawTheta hRawTheta raw F eFixed TT FT hFT n hdisplacement hinversion hLang hB hT hodd hoddE3 R degreeSign hchi hGalois hinner hcomp hproper =>
      obtain ⟨P, _⟩ := TrialityToralPrimitiveApplicationR54.original_toral_from_primitive_coprime_geometry
        phi f recognition chi psi hpsi B T theta hintersection hcover E3 Em thetaLower hthetaLower u huH m hperiod horder hgen eLower rawTheta hRawTheta raw F eFixed TT FT hFT n hdisplacement hinversion hLang hB hT hodd hoddE3 R degreeSign hchi hGalois hinner hcomp hproper
      exact ⟨P⟩

end Feit.TrialityToralOriginalCasesR54
