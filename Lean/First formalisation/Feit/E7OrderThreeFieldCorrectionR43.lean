import Feit.CenterFreeEndomorphismRationalityR12
import Feit.ComponentCharacterStabilizer

/-!
# Remove the original rational inner correction in odd E7

Current `e7_order_three.tex`, the two inverse-parameter field cases (A8).
The saved centre-free commuting-map lemma is reused, not reproved. It places
the SAME correcting element in the actual finite fixed group. The original
corrected action is then identified with its inner correction of the
prescribed field action. Ordinary Jordan covariance and fixed labels imply
ordinary field invariance of the same character family. No order-two lift,
delta-power identity or field-invariance conclusion is assumed.
-/

noncomputable section
namespace Feit.E7OrderThreeFieldCorrectionR43

variable {G : Type*} [Group G] (F f : G →* G) (c : G)
  (hcenter : Subgroup.center G = ⊥)
  (hsurj : Function.Surjective (F.comp f))
  (hcomm : Function.Commute (F : G → G) (f : G → G))
  (hcorrect : Function.Commute (F : G → G) (fun x => c * f x * c⁻¹))
  (D : Subgroup G) (hD : ∀ x, x ∈ D ↔ F x = x)
  (phi delta : MulAut D)
  (hphi : ∀ x : D, (phi x : G) = f x)
  (hdelta : ∀ x : D, (delta x : G) = c * f x * c⁻¹)

/-- Rationality of the same correcting element follows from actual map
commutation and point surjectivity, not from Lang surjectivity alone. -/
def originalCorrector : D :=
  ⟨c, (hD c).mpr (CenterFreeEndomorphismRationalityR12.fixed_of_corrected_commute
    F f c hcenter hsurj hcomm hcorrect)⟩

include hphi hdelta in
/-- The full corrected action on the original fixed group is literally inner
times the prescribed field automorphism. -/
theorem corrected_action :
    delta = MulAut.conj (originalCorrector F f c hcenter hsurj hcomm hcorrect D hD) * phi := by
  ext x
  change (delta x : G) = c * (phi x : G) * c⁻¹
  rw [hdelta, hphi]

include hcenter hsurj hcomm hcorrect hD hphi hdelta in
/-- Inner invariance removes the correction for the same ordinary character. -/
theorem field_fixed (chi : OrdinaryIrreducibleCharacter D)
    (hfixed : ∀ x, chi.character (delta x) = chi.character x) :
    phi ∈ chi.automorphismStabilizer := by
  intro x
  have hx := hfixed x
  rw [corrected_action F f c hcenter hsurj hcomm hcorrect D hD phi delta hphi hdelta] at hx
  simpa only [MulAut.mul_apply, MulAut.conj_apply, chi.character_conj] using hx

include hcenter hsurj hcomm hcorrect hD hphi hdelta in
/-- Canonical ordinary covariance and the already established label
fixedness suffice; field invariance is the output for every original label. -/
theorem field_fixed_of_covariance {I : Type*}
    (chi : I → OrdinaryIrreducibleCharacter D) (label : Equiv.Perm I)
    (hcovariance : ∀ i x, (chi i).character (delta x) = (chi (label i)).character x)
    (hlabel : ∀ i, label i = i) :
    ∀ i, phi ∈ (chi i).automorphismStabilizer := by
  intro i
  apply field_fixed F f c hcenter hsurj hcomm hcorrect D hD phi delta hphi hdelta (chi i)
  intro x
  simpa only [hlabel i] using hcovariance i x

end Feit.E7OrderThreeFieldCorrectionR43
