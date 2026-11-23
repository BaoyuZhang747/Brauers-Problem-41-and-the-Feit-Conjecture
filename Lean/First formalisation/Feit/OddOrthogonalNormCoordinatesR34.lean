import Feit.OddClassicalC4LowerR34
import Feit.TrialityUnipotentOddLowerR33

/-! The ordinary-f norm in the original B_n hyperbolic GL3 block.
The chosen quarter rotation is literally j=[0,1;-1,0], as in the manuscript.
The selected norm solution retains its actual diag(SL2,1) coordinates for
the subsequent third-hyperbolic-pair torus calculation. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalNormCoordinatesR34
open Matrix FieldPrimeCyclicTwelveMatricesR32 TrialityUnipotentMatricesR33
open TrialityUnipotentOddCoordinatesR33 TrialityUnipotentOddDescentR33
open TrialityUnipotentOddTorusR33 TrialityUnipotentOddFrobeniusR33
open TrialityUnipotentNormCarrierR32 CyclicAutomorphismAmbient
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 FiniteFieldFixedMatricesR3
open scoped MatrixGroups

variable {k L : Type*} [Field k] [Finite k] [Field L]

/-- Literal support data of the selected rotation, not a published premise. -/
def RotationCoordinates (M : SL(3, k)) : Prop :=
  ∃ a b : k, (M : Matrix (Fin 3) (Fin 3) k) = !![a, -b, 0; b, a, 0; 0, 0, 1]

theorem descend_rotation_coordinates (e : k →+* L) (tau : MulAut Lˣ) (f : ℕ)
    (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (hg : ∀ t a b, parameterHom tau f i hi h2 t a b ^ Nat.card k =
      parameterHom tau f i hi h2 t a b) (t : fixedTorus tau f) :
    RotationCoordinates (descend e (parameterHom tau f i hi h2) hg t) := by
  let M := descend e (parameterHom tau f i hi h2) hg t
  have hm (a b : Fin 3) : e (M a b) = rotation i hi h2 t.val a b :=
    congrArg (fun X : SL(3, L) => X a b)
      (descend_map e (parameterHom tau f i hi h2) hg t)
  have ha : e (M 0 0) = realPart t.val := hm 0 0
  have hb : e (M 1 0) = imagPart i t.val := hm 1 0
  refine ⟨M 0 0, M 1 0, ?_⟩
  ext a b
  apply e.injective
  rw [hm]
  fin_cases a <;> fin_cases b <;> simp [rotation, ha, hb]

variable {D F : Type*} [Group D] [Finite D] [Field F] [Finite F]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- The native norm theorem on the prescribed subsystem and positive field map. -/
theorem original_lower (e : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (iota : SL(3, k) →* D) (hiota : Function.Injective iota) (phi : MulAut D)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    (hphi : orderOf phi = f) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ M : SL(3, k), RotationCoordinates M ∧ Commute (iota M) (iota blockQuarter) ∧
      word phi (iota M) ^ f = SemidirectProduct.inl ((iota blockQuarter) ^ 2) ∧
      CyclicNormCarrier.carrier (lower phi (iota blockQuarter)) (word phi (iota M)) ⊓
        normal phi = lower phi (iota blockQuarter) ∧
      normal phi ⊔ CyclicNormCarrier.carrier (lower phi (iota blockQuarter))
        (word phi (iota M)) = ⊤ ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi (iota blockQuarter) (iota M) alpha) := by
  have h2 : (2 : L) ≠ 0 := by
    intro h
    apply h2k
    apply e.injective
    simpa only [map_ofNat, map_zero] using h
  obtain ⟨i, hi, tau, hc, hneg, hN⟩ := exists_rotation_norm_data F L f hf h2
  let g := parameterHom tau f i hi h2
  have hg : ∀ t a b, g t a b ^ Nat.card k = g t a b :=
    parameter_entries_fixed f hcard tau i hi h2 hc
  let d : fixedTorus tau f →* SL(3, k) := descend e g hg
  have hbase (a : k) : e (qFrobeniusEquiv F k a) = qFrobeniusEquiv F L (e a) := by
    rw [qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, map_pow]
  have hd (t : fixedTorus tau f) : d (torusAutomorphism tau f t) =
      SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom (d t) :=
    descend_equivariant e g hg (torusAutomorphism tau f)
      (qFrobeniusEquiv F k) (qFrobeniusEquiv F L) hbase
      (parameter_covariance tau f i hi h2 (qFrobeniusEquiv F L) hc) t
  have hcomm (t : fixedTorus tau f) : Commute (d t) (blockQuarter : SL(3, k)) := by
    have ho : Commute (d t) (oddMatrix : SL(3, k)) := by
      apply descend_commutes e g hg oddMatrix
      intro t
      rw [TrialityUnipotentOddLowerR33.map_oddMatrix]
      exact rotation_commutes i hi h2 t.val
    rw [oddMatrix_eq_inv] at ho
    simpa only [inv_inv] using ho.inv_right
  have hsq : ((blockQuarter : SL(3, k))⁻¹) ^ 2 = blockQuarter ^ 2 := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact blockQuarter_four
  have hvalue : d (negOne tau f hneg) = (blockQuarter : SL(3, k)) ^ 2 := by
    have ho : d (negOne tau f hneg) = (oddMatrix : SL(3, k)) ^ 2 := by
      apply descend_value e g hg
      rw [map_pow, TrialityUnipotentOddLowerR33.map_oddMatrix]
      exact parameter_neg_one tau f hneg i hi h2
    simpa only [oddMatrix_eq_inv, hsq] using ho
  obtain ⟨_, hfixed⟩ := original_odd iota hiota phi (qFrobeniusEquiv F k) he h2k
  have hquarter : iota blockQuarter = (iota oddMatrix)⁻¹ := by
    rw [oddMatrix_eq_inv, map_inv, inv_inv]
  have hu : orderOf (iota blockQuarter) = 4 :=
    (orderOf_injective iota hiota _).trans (blockQuarter_order h2k)
  have hfu : phi (iota blockQuarter) = iota blockQuarter := by
    rw [hquarter, map_inv, hfixed]
  have hequiv (t : fixedTorus tau f) : (iota.comp d) (torusAutomorphism tau f t) =
      phi ((iota.comp d) t) := by
    change iota (d (torusAutomorphism tau f t)) = phi (iota (d t))
    rw [hd, he]
  have hcommD (t : fixedTorus tau f) : Commute ((iota.comp d) t) (iota blockQuarter) :=
    (hcomm t).map iota
  have hvalueD : (iota.comp d) (negOne tau f hneg) = (iota blockQuarter) ^ 2 := by
    change iota (d (negOne tau f hneg)) = _
    rw [hvalue, map_pow]
  obtain ⟨t, _, hp, hint, hcover, hline⟩ := OddClassicalC4LowerR34.negative_from_norm
    phi (torusAutomorphism tau f) (iota.comp d) f hphi hequiv
    (iota blockQuarter) hu hfu hcommD (negOne tau f hneg) (negOne_fixed tau f hneg)
    hvalueD (restricted_norm_surjective tau f hN) alpha halpha
  exact ⟨d t, descend_rotation_coordinates e tau f i hi h2 hg t,
    hcommD t, hp, hint, hcover, hline⟩

end Feit.OddOrthogonalNormCoordinatesR34
