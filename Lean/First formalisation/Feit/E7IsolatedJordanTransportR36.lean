import Feit.F4IsolatedJordanAdapterR34

/-! The order-three E7 Jordan deduction uses the full rational centralizer.
The finite covering image may have index three.  Only its published injective
unipotent restriction correspondence is used, never injectivity on all class
functions.  Shifted Weyl coefficients retain the unitary preferred-extension
sign and longest-element shift.  No factor-degree injection is required. -/
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace Feit.E7IsolatedJordanTransportR36

/-- Reindex the actual uniform formula on the covering group.  The shift z
is fixed by the Weyl conjugator p; this is essential in the unitary case. -/
theorem uniform_label_fixed
    {I C U W : Type*} [Group C] [Group W] [Fintype W]
    (unipotent : I → Irr C) (cover : U → C)
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rho : I → Irr W) (R : W → U → ℂ) (scale : I → ℂ) (z : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rho i (w * z) * R w x)
    (label : Equiv.Perm I) (a : U → U) (p : W) (hpz : Commute p z)
    (hcov : ∀ i x, unipotent (label i) (cover x) = unipotent i (cover (a x)))
    (hR : ∀ w x, R w (a x) = R (p * w * p⁻¹) x) (i : I) :
    label i = i := by
  apply hres
  funext x
  change unipotent (label i) (cover x) = unipotent i (cover x)
  rw [hcov, hformula, hformula]
  congr 1
  simp_rw [hR]
  refine Fintype.sum_equiv (MulAut.conj p).toEquiv _ _ ?_
  intro w
  change rho i (w * z) * R (p * w * p⁻¹) x =
    rho i ((p * w * p⁻¹) * z) * R (p * w * p⁻¹) x
  have heq : (p * w * p⁻¹) * z = p * (w * z) * p⁻¹ := by
    simpa only [mul_assoc] using congrArg (fun y => p * w * y) hpz.inv_left.eq
  rw [heq, Irr.apply_conj]

/-- Apply the universal canonical Jordan criterion to the SAME order-three
parameter and full-centralizer unipotent family.  The original source supplies
the uniform formulas, literal torus transports and canonical covariance.
Rationality and field fixedness of the original characters are outputs. -/
theorem rational_and_field_invariant
    {T D I U W : Type*} [Group T] [Finite T] [Group D] [Group W] [Fintype W]
    (s : D) (hs : orderOf s = 3) (phi : MulAut T)
    (factorDegrees : I → ℕ × ℕ)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phi 3 factorDegrees)
    (n : D) (hn : n * s * n⁻¹ = s⁻¹)
    (unipotent : I → Irr (Subgroup.centralizer ({s} : Set D)))
    (hrational : ∀ i x, ∃ q : ℚ, unipotent i x = (q : ℂ))
    (cover : U → Subgroup.centralizer ({s} : Set D))
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rho : I → Irr W) (R : W → U → ℂ) (scale : I → ℂ) (z : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rho i (w * z) * R w x)
    (p : W) (hpz : Commute p z)
    (opposition field : U → U)
    (hopposition : ∀ i x,
      unipotent (J.conjugationLabel s⁻¹ n i) (cover x) =
        unipotent i (cover (opposition x)))
    (hoppositionR : ∀ w x, R w (opposition x) = R (p * w * p⁻¹) x)
    (hfield : ∀ i x, unipotent (J.fieldLabel i) (cover x) =
      unipotent i (cover (field x)))
    (hfieldR : ∀ w x, R w (field x) = R w x)
    (hcoefficient : ∀ tau i x,
      unipotent (J.coefficientLabel tau i) x = tau (unipotent i x))
    (hidentity : ∀ i, J.conjugationLabel s 1 i = i)
    (hchoice : ∀ t w v, w * s * w⁻¹ = t → v * s * v⁻¹ = t →
      J.conjugationLabel t w = J.conjugationLabel t v)
    (hparameter : J.fieldParameter = s⁻¹) :
    (∀ i, (J.character s i).field ≤ ⊥) ∧
      ∀ i g, J.character s i (phi g) = J.character s i g := by
  have hoppfixed (i : I) : J.conjugationLabel s⁻¹ n i = i :=
    uniform_label_fixed unipotent cover hres rho R scale z hformula
      (J.conjugationLabel s⁻¹ n) opposition p hpz
      hopposition hoppositionR i
  have hfieldfixed (i : I) : J.fieldLabel i = i := by
    apply uniform_label_fixed unipotent cover hres rho R scale z hformula
      J.fieldLabel field 1 (Commute.one_left z) hfield
    intro w x
    simpa only [one_mul, inv_one, mul_one] using hfieldR w x
  have hcoefffixed (tau : ℂ ≃ₐ[ℚ] ℂ) (i : I) : J.coefficientLabel tau i = i := by
    apply hres
    funext x
    change unipotent (J.coefficientLabel tau i) (cover x) = unipotent i (cover x)
    rw [hcoefficient]
    obtain ⟨q, hq⟩ := hrational i (cover x)
    rw [hq]
    exact map_ratCast tau q
  have hconjfixed (r : ℕ) (hr : Nat.Coprime r 3) (w : D)
      (hw : w * s * w⁻¹ = s ^ r) (i : I) :
      J.conjugationLabel (s ^ r) w i = i := by
    rcases G2IsolatedRationalInversionR30.order_three_power s hs r hr with h | h
    · have h1 : (1 : D) * s * 1⁻¹ = s ^ r := by simpa only [one_mul, inv_one, mul_one] using h.symm
      rw [hchoice (s ^ r) w 1 hw h1, h]
      exact hidentity i
    · have hn' : n * s * n⁻¹ = s ^ r := hn.trans h.symm
      rw [hchoice (s ^ r) w n hw hn', h]
      exact hoppfixed i
  constructor
  · intro i
    apply J.sv_criterion i
    intro tau
    have hm : 0 < Monoid.exponent T := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    obtain ⟨r, _hrlt, hr, hroot⟩ :=
      TorusFourierCoefficientFieldR3.exists_root_power_action hm
        (Complex.isPrimitiveRoot_exp (Monoid.exponent T) hm.ne') tau
    have hdiv : 3 ∣ Monoid.exponent T := by
      rw [J.common_exponent, ← hs]
      exact Monoid.order_dvd_exponent s
    have hr3 := hr.of_dvd_right hdiv
    refine ⟨r, hr, hroot,
      G2IsolatedRationalInversionR30.power_conjugator s hs n hn r hr3, ?_⟩
    intro w hw
    exact (hconjfixed r hr3 w hw i).trans (hcoefffixed tau i).symm
  · intro i g
    have hchar : J.character s⁻¹ i = J.character s i := by
      simpa only [hoppfixed i] using J.conjugation_character s⁻¹ n hn i
    calc
      J.character s i (phi g) =
          J.character J.fieldParameter (J.fieldLabel i) (phi.symm (phi g)) :=
        J.ordinary_covariance i (phi g)
      _ = J.character s i g := by
        rw [phi.symm_apply_apply, hfieldfixed i, hparameter, hchar]

end Feit.E7IsolatedJordanTransportR36
