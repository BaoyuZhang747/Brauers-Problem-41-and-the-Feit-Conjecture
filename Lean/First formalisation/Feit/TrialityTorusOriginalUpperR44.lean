import Feit.SignedGaloisOperatorFieldR7
import Feit.CyclotomicConjugation
import Feit.OddDualityTheorem
import Feit.CharacterExtensionJoining
import Feit.VirtualFiberProductSource

/-! The original toral Step5 upper character. The SAME signed DL operator,
its coefficient covariance, and its rational-inner covariance for the SAME
torus inverter imply that the original chi is real. The retained odd-duality
theorem then constructs its unique real extension on the literal E3 preimage.
No real-character, extension, or character-field-containment conclusion is an
input. The raw operator covariance/source applicability, actual inverter,
ambient invariance and cyclic odd E3 remain explicit original/source data.
This does not construct the lower extension or the final cyclic join. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTorusOriginalUpperR44
open CharacterExtensions

variable {A T : Type} [Group A] [Finite A] [Group T] [Finite T]
  (S : Subgroup A) [S.Normal] (chi : Irr S) (theta : Irr T)
  (R : (T → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (k : ℕ)
  (hchi : ∀ x, chi x = ((-1 : cyclotomicClosure)^k * R theta.closureValue x : ℂ))
  (hGalois : ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : S),
    R (fun t => tau (theta.closureValue t)) x = tau (R theta.closureValue x))
  (j : S) (a : MulAut T) (hinverter : ∀ t, a t = t⁻¹)
  (hinner : ∀ x : S,
    R (fun t => theta.closureValue (a t)) x = R theta.closureValue (j * x * j⁻¹))

include hchi hGalois hinverter hinner in
/-- Signed DL covariance is applied to the same original chi, theta and j. -/
theorem original_real (x : S) : star (chi x) = chi x := by
  have htheta : (fun t => closureConjugation (theta.closureValue t)) =
      fun t => theta.closureValue (a t) := by
    funext t
    apply Subtype.ext
    simp only [closureConjugation_coe, Irr.closureValue_coe,
      hinverter, VirtualFiberProduct.irr_inv]
  have hclosure : closureConjugation (chi.closureValue x) =
      (-1 : cyclotomicClosure)^k * R theta.closureValue (j * x * j⁻¹) := by
    rw [SignedGaloisOperatorFieldR7.closure_equality R chi theta k hchi,
      map_mul, map_pow, map_neg, map_one, ← hGalois closureConjugation x,
      htheta, hinner]
  have hcomplex := congrArg (fun z : cyclotomicClosure => (z : ℂ)) hclosure
  rw [closureConjugation_coe, Irr.closureValue_coe] at hcomplex
  exact hcomplex.trans ((hchi (j * x * j⁻¹)).symm.trans (chi.apply_conj x j))

include hchi hGalois hinverter hinner in
/-- The same original upper extension on A3, with exact Q(chi) and its
derived inclusion in Q(theta). No split presentation of A3 is required. -/
theorem original_odd_upper
    (E3 : Subgroup (A ⧸ S)) [IsCyclic E3] (hodd : Odd (Nat.card E3))
    (hBrauer : BrauerRealisationInput (quotientPreimage S E3))
    (hinv : ∀ b : A, ∀ x : S, chi (conjugationAction S b x) = chi x) :
    ∃ X3 : OnPreimage S chi E3,
      (∀ b : quotientPreimage S E3, star (X3 b) = X3 b) ∧
      X3.val.field = chi.field ∧ X3.val.field ≤ theta.field ∧
      ∀ Y : OnPreimage S chi E3,
        (∀ b : quotientPreimage S E3, star (Y b) = Y b) → Y = X3 := by
  let A3 := quotientPreimage S E3
  let N3 := S.subgroupOf A3
  let hle := le_quotientPreimage S E3
  let chi3 := normalCharacter S chi A3 hle
  let e := preimageQuotientEquiv S E3
  letI : IsCyclic (A3 ⧸ N3) := e.isCyclic.mpr inferInstance
  have hodd3 : Odd (Nat.card (A3 ⧸ N3)) := by
    rw [Nat.card_congr e.toEquiv]
    exact hodd
  have hinv3 (b : A3) (x : N3) : chi3 (conjugationAction N3 b x) = chi3 x := by
    rw [normalCharacter_apply, normalCharacter_apply]
    exact hinv (b : A) (Subgroup.subgroupOfEquivOfLe hle x)
  have hreal3 (x : N3) : star (chi3 x) = chi3 x := by
    rw [normalCharacter_apply]
    exact original_real S chi theta R k hchi hGalois j a hinverter hinner _
  obtain ⟨X3, hreal, hfield, hunique⟩ :=
    unique_real_extension N3 chi3 hodd3 hBrauer hinv3 hreal3
  have hfield' : X3.val.field = chi.field :=
    hfield.trans (normalCharacter_field S chi A3 hle)
  exact ⟨X3, hreal, hfield', hfield'.le.trans
    (SignedGaloisOperatorFieldR7.field_le R chi theta k hchi hGalois), hunique⟩

end Feit.TrialityTorusOriginalUpperR44
