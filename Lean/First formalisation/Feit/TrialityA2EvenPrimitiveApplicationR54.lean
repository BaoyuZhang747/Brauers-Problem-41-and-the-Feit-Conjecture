import Feit.TrialityA2OriginalEvenSeriesMatchedR49
import Feit.TrialityCoprimePrimitiveContextR54
import Feit.TrialityOriginalFixingRootSelectorR51

/-! Original even-f A2 application with the finite-Levi source constructed
from primitive normal-only geometry. Raw parameter/series data itself proves
the selected generator equality; neither that equality nor Dm is an input.
Original raw geometric population and branch incidence remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2EvenPrimitiveApplicationR54
open CharacterExtensions EvenDTrialityA2InvarianceR44
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48

theorem selected_eq {S T : Type} [Group S] [Fintype S] [Group T]
    (phi : MulAut S) (chi : Label → Irr S) (H : Subgroup (Ambient phi))
    (theta : Label → Irr ((normal phi).subgroupOf H)) (t : T)
    (D : TrialityA2OriginalSeriesR49.RawEvenSource (normal phi) H
      (fun l => originalCharacter phi (chi l)) theta t) (l : Label) :
    phi = phi ^ selectedPower phi (chi l) := by
  let D0 := TrialityA2OriginalSeriesR49.RawEvenSource.toSource
    (normal phi) H (fun l => originalCharacter phi (chi l)) theta t D
  have hinv := generator_invariant phi (chi l)
    (fun a n => TrialityA2EvenSourceR48.Source.upper_invariant
      (normal phi) H (fun l => originalCharacter phi (chi l)) theta D0 a l n)
  have hfix : Irr.automorphism phi (chi l) = chi l :=
    (Irr.automorphism_eq_self_iff phi (chi l)).mpr hinv
  have hle : Subgroup.zpowers phi ≤ SelectorStabilizerGeometryR2.automorphisms (chi l) :=
    Subgroup.zpowers_le.mpr hfix
  have hsub : Subgroup.zpowers phi = Subgroup.zpowers (phi ^ selectedPower phi (chi l)) := by
    have h := (CyclicCharacterStabilizerR12.selected_data phi (chi l)).2.1
    rw [CyclicCharacterStabilizerR12.stabilizer_image, inf_eq_left.mpr hle] at h
    exact h
  have hstep := TrialityOriginalFixingRootSelectorR51.original_fixed_step_one phi phi (chi l) hsub
  rw [hstep, pow_one]

theorem original_even_from_primitive_geometry
    {S T : Type} [Group S] [Fintype S] [Group T]
  (phi : MulAut S) (f : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
  (chi : Label → Irr S)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) (hcover : (CyclicAutomorphismAmbient.normal phi) ⊔ H=⊤)
  (theta : Label → Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal phi) H)) (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient phi) ⧸ (CyclicAutomorphismAmbient.normal phi)))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (t : T)
    (D : TrialityA2OriginalSeriesR49.RawEvenSource (CyclicAutomorphismAmbient.normal phi) H (fun l => originalCharacter phi (chi l)) theta t)
    (um : actualUpper (CyclicAutomorphismAmbient.normal phi) Em) (hum : (um : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (m : ℕ) (hperiodm : um^m=1) (horderm : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) Em um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) Em um)=⊤)
    (raw : ∀ l, TrialityCoprimePrimitiveContextR54.Context
      phi H Em um hum (MulEquiv.refl ((normal phi).subgroupOf H))
      (k := k) (p := p) phi (chi l)
      (selected_eq phi chi H theta t D l) (theta l))
    (u3 : actualUpper (CyclicAutomorphismAmbient.normal phi) E3) (hu3 : (u3 : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (n3 : ℕ) (hperiod3 : u3^n3=1) (horder3 : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) E3 u3)=n3)
    (hgen3 : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) E3 u3)=⊤)
    (hEta : ∀ c t, D.eta (torusOriginal (CyclicAutomorphismAmbient.normal phi) H E3 (lowerAction (CyclicAutomorphismAmbient.normal phi) H E3 u3 hu3 c t))=
      D.eta (torusOriginal (CyclicAutomorphismAmbient.normal phi) H E3 t))
    (hodd : Odd (Nat.card E3)) (hcomp : Em.IsComplement' E3)
    (hproper : (CyclicAutomorphismAmbient.normal phi) ⊓ H<(CyclicAutomorphismAmbient.normal phi)) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  have Dm : ∀ l, TrialityFiniteLeviOriginalLocalR48.Source
      («N» := normal phi) (H := H) (E := Em) (u := um) (huH := hum)
      (k := k) (p := p) (chi := originalCharacter phi (chi l)) (theta := theta l) := by
    intro l
    have heq : VirtualFiberProduct.pullbackIrr
        (MulEquiv.refl ((normal phi).subgroupOf H)) (theta l) = theta l := by
      apply Irr.ext
      intro n
      exact VirtualFiberProduct.pullbackIrr_apply _ _ n
    simpa only [heq] using
      (TrialityCoprimePrimitiveContextR54.Context.source phi H Em um hum
        (MulEquiv.refl ((normal phi).subgroupOf H)) (raw l))
  exact TrialityA2OriginalEvenSeriesMatchedR49.original_even_from_parameter_series
    phi f recognition chi H hcover theta Em E3 t D um hum m hperiodm horderm hgenm Dm
    u3 hu3 n3 hperiod3 horder3 hgen3 hEta hodd hcomp hproper

end Feit.TrialityA2EvenPrimitiveApplicationR54
