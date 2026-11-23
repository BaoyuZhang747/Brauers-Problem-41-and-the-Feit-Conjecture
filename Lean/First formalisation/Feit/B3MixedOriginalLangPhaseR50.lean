import Feit.LangNormCarrier

/-! Specialize the retained Lang calculation to the same finite normal
group and transport its prime-field trace line. The Lang witness is chosen
by the original source application; its correction, power and line
invariance are deductions on that witness, not new source outcomes. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalLangPhaseR50

theorem original_field_lift
    {X N Q : Type*} [Group X] [Group N] [Group Q]
    (F : X →* X) (f : ℕ) (i : N →* X) (hi : Function.Injective i)
    (hfixed : ∀ x : X, F^[f] x = x → ∃ n : N, i n = x)
    (action : Q →* MulAut N) (phi : Q)
    (hphi : phi ^ f = 1) (hcompat : ∀ n : N, i (action phi n) = F (i n))
    (b : X) (epsilon : N)
    (hLang : b⁻¹ * F^[f] b = (i epsilon)⁻¹)
    (hepsilon : F (i epsilon) = i epsilon) (hcomm : Commute b (i epsilon)) :
    ∃ g : N, i g = LangNormCarrier.lift F b ∧
      (⟨g, phi⟩ : N ⋊[action] Q) ^ f = SemidirectProduct.inl epsilon := by
  obtain ⟨g, hg⟩ := hfixed (LangNormCarrier.lift F b)
    (LangNormCarrier.lift_fixed F f b (i epsilon) hLang hepsilon)
  refine ⟨g, hg, ?_⟩
  obtain ⟨hleft, hright⟩ := LangNormCarrier.semidirect_power
    F f b (i epsilon) hLang action i phi hcompat g hg hphi
  apply SemidirectProduct.ext
  · apply hi
    change i (((⟨g, phi⟩ : N ⋊[action] Q) ^ f).left) = i epsilon
    calc
      _ = b * i epsilon * b⁻¹ := hleft
      _ = i epsilon := by rw [hcomm.eq]; simp only [mul_assoc, mul_inv_cancel, mul_one]
  · exact hright

theorem original_corrected_field_square
    {X U : Type*} [Group X] [Group U]
    (F : X →* X) (i : U →* X) (hi : Function.Injective i) (b : X)
    (gamma phi delta : MulAut U)
    (hgamma : ∀ u, i (gamma u) = b * i u * b⁻¹)
    (hphi : ∀ u, i (phi u) = F (i u))
    (hdelta : ∀ u, i (delta u) =
      LangNormCarrier.lift F b * F (i u) * (LangNormCarrier.lift F b)⁻¹)
    (u : U) : delta (gamma u) = gamma (phi u) := by
  apply hi
  calc
    i (delta (gamma u)) = LangNormCarrier.lift F b * F (i (gamma u)) *
        (LangNormCarrier.lift F b)⁻¹ := hdelta (gamma u)
    _ = LangNormCarrier.lift F b * F (b * i u * b⁻¹) *
        (LangNormCarrier.lift F b)⁻¹ :=
      congrArg (fun x => LangNormCarrier.lift F b * F x *
        (LangNormCarrier.lift F b)⁻¹) (hgamma u)
    _ = b * F (i u) * b⁻¹ := by
      simp only [LangNormCarrier.lift, map_mul, map_inv, mul_inv_rev,
        inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    _ = i (gamma (phi u)) :=
      ((hgamma (phi u)).trans (congrArg (fun x => b * x * b⁻¹) (hphi u))).symm

theorem original_conjugated_line_fixed
    {X U C : Type*} [Group X] [Group U] [CommGroup C]
    (F : X →* X) (i : U →* X) (hi : Function.Injective i) (b : X)
    (gamma phi delta : MulAut U)
    (hgamma : ∀ u, i (gamma u) = b * i u * b⁻¹)
    (hphi : ∀ u, i (phi u) = F (i u))
    (hdelta : ∀ u, i (delta u) =
      LangNormCarrier.lift F b * F (i u) * (LangNormCarrier.lift F b)⁻¹)
    (beta : U →* C) (hbeta : ∀ u, beta (phi u) = beta u) :
    (beta.comp gamma.symm.toMonoidHom).comp delta.toMonoidHom =
      beta.comp gamma.symm.toMonoidHom := by
  apply MonoidHom.ext
  intro u
  obtain ⟨v, rfl⟩ := gamma.surjective u
  change beta (gamma.symm (delta (gamma v))) = beta (gamma.symm (gamma v))
  rw [original_corrected_field_square F i hi b gamma phi delta hgamma hphi hdelta]
  simp only [gamma.symm_apply_apply, hbeta]

set_option pp.maxSteps 20000 in
#check original_field_lift
set_option pp.maxSteps 20000 in
#check original_corrected_field_square
set_option pp.maxSteps 20000 in
#check original_conjugated_line_fixed

end Feit.B3MixedOriginalLangPhaseR50
