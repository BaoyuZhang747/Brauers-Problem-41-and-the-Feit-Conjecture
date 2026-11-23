import Feit.E7IsolatedJordanTransportR36

/-!
# Odd-E7 order-three rationality without an inverse field-parameter premise

Current `e7_order_three.tex`, A4-A6 in the reviewed original application.
The old combined rationality/field theorem only handles its stated inverse
field parameter. Here the rationality implication is exposed independently:
the native shifted uniform-label calculation and order-three power lemmas
feed the same canonical SV criterion. No field-parameter equality, factor
degree injection, finite-cover surjectivity or original rationality is assumed.
-/

noncomputable section
namespace Feit.E7OrderThreeJordanRationalityR43

/-- The actual full-centralizer unipotent family supplies rationality in
both ordinary-field parameter cases. The shifted unitary formula is retained. -/
theorem field_le_bot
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
    (p : W) (hpz : Commute p z) (opposition : U → U)
    (hopposition : ∀ i x,
      unipotent (J.conjugationLabel s⁻¹ n i) (cover x) =
        unipotent i (cover (opposition x)))
    (hoppositionR : ∀ w x, R w (opposition x) = R (p * w * p⁻¹) x)
    (hcoefficient : ∀ tau i x,
      unipotent (J.coefficientLabel tau i) x = tau (unipotent i x))
    (hidentity : ∀ i, J.conjugationLabel s 1 i = i)
    (hchoice : ∀ t w v, w * s * w⁻¹ = t → v * s * v⁻¹ = t →
      J.conjugationLabel t w = J.conjugationLabel t v) :
    ∀ i, (J.character s i).field ≤ ⊥ := by
  have hoppfixed (i : I) : J.conjugationLabel s⁻¹ n i = i :=
    E7IsolatedJordanTransportR36.uniform_label_fixed unipotent cover hres rho R scale z
      hformula (J.conjugationLabel s⁻¹ n) opposition p hpz hopposition hoppositionR i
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
    · have h1 : (1 : D) * s * 1⁻¹ = s ^ r := by
        simpa only [one_mul, inv_one, mul_one] using h.symm
      rw [hchoice (s ^ r) w 1 hw h1, h]
      exact hidentity i
    · have hn' : n * s * n⁻¹ = s ^ r := hn.trans h.symm
      rw [hchoice (s ^ r) w n hw hn', h]
      exact hoppfixed i
  intro i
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

end Feit.E7OrderThreeJordanRationalityR43
