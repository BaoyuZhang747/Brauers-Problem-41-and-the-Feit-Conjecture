import Feit.TrialityUnipotentOddFrobeniusR33

/-! The original odd-characteristic lower pair, constructed on the same
finite field, prescribed subsystem embedding, full positive 3f complement
and prescribed alpha. Norm selection, field descent and carrier geometry
are deductions from the existing explicit scalar and matrix calculations. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentOddLowerR33
open Matrix TrialityUnipotentOddCoordinatesR33 TrialityUnipotentOddDescentR33
open TrialityUnipotentOddTorusR33 TrialityUnipotentOddFrobeniusR33
open TrialityUnipotentMatricesR33 TrialityUnipotentNormCarrierR32
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 FiniteFieldFixedMatricesR3
open CyclicAutomorphismAmbient
open scoped MatrixGroups

variable {S : Type*} [Group S] [Finite S]

/-- The actual same-word geometry and faithful line needed by the manuscript. -/
def LowerConclusion (phi : MulAut S) (u : S) (f : ℕ) (alpha : cyclotomicClosureˣ) : Prop :=
  ∃ x : S, Commute x u ∧
    word phi x ^ (3 * f) = SemidirectProduct.inl (u ^ 2) ∧
    CyclicNormCarrier.carrier (lower phi u) (word phi x) ⊓ normal phi = lower phi u ∧
    normal phi ⊔ CyclicNormCarrier.carrier (lower phi u) (word phi x) = ⊤ ∧
    Nat.card (CyclicNormCarrier.carrier (lower phi u) (word phi x)) = 4 * (3 * f) ∧
    Nonempty (TrialityUnipotentC4LineR32.Data phi u x alpha)

theorem map_oddMatrix {k L : Type*} [Field k] [Field L] (e : k →+* L) :
    SpecialLinearGroup.map e (oddMatrix : SL(3, k)) = (oddMatrix : SL(3, L)) := by
  apply Subtype.ext
  change (!![0, -1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k).map e =
    !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

variable {F k L : Type*} [Field F] [Finite F] [Field k] [Finite k]
  [Algebra F k] [Algebra.IsAlgebraic F k] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

theorem lower_from_torus (e : k →+* L) (f : ℕ)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota) (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    (hphi : orderOf phi = 3 * f) (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (tau : MulAut Lˣ)
    (hc : ∀ z : Lˣ, rotation i hi h2 (tau z) =
      SpecialLinearGroup.map (qFrobeniusEquiv F L).toRingHom (rotation i hi h2 z))
    (hneg : tau (-1) = -1) (hN : Function.Surjective (norm tau 1 f))
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1) :
    LowerConclusion phi (iota oddMatrix) f alpha := by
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
  have hcomm (t : fixedTorus tau f) : Commute (d t) (oddMatrix : SL(3, k)) := by
    apply descend_commutes e g hg oddMatrix
    intro t
    rw [map_oddMatrix]
    exact rotation_commutes i hi h2 t.val
  have hvalue : d (negOne tau f hneg) = (oddMatrix : SL(3, k)) ^ 2 := by
    apply descend_value e g hg
    rw [map_pow, map_oddMatrix]
    exact parameter_neg_one tau f hneg i hi h2
  obtain ⟨hu, hfu⟩ := original_odd iota hiota phi (qFrobeniusEquiv F k) he h2k
  have hequiv (t : fixedTorus tau f) : (iota.comp d) (torusAutomorphism tau f t) =
      phi ((iota.comp d) t) := by
    change iota (d (torusAutomorphism tau f t)) = phi (iota (d t))
    rw [hd, he]
  have hcommS (t : fixedTorus tau f) : Commute ((iota.comp d) t) (iota oddMatrix) :=
    (hcomm t).map iota
  have hvalueS : (iota.comp d) (negOne tau f hneg) = (iota oddMatrix) ^ 2 := by
    change iota (d (negOne tau f hneg)) = _
    rw [hvalue, map_pow]
  obtain ⟨t, ht, hp, hint, hcover, hcardH, hline⟩ :=
    TrialityUnipotentC4LineR32.exists_norm_lower phi (torusAutomorphism tau f)
      (iota.comp d) f hphi (restriction_period tau f) hequiv
      (iota oddMatrix) hu hfu hcommS (negOne tau f hneg) (negOne_fixed tau f hneg)
      hvalueS (restricted_norm_surjective tau f hN) alpha halpha
  exact ⟨(iota.comp d) t, hcommS t, hp, hint, hcover, hcardH, hline⟩

variable [IsAlgClosed L]

/-- The original finite-field endpoint uses only the actual subsystem embedding. -/
theorem original_odd_lower (e : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota) (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    (hphi : orderOf phi = 3 * f) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1) :
    LowerConclusion phi (iota oddMatrix) f alpha := by
  have h2 : (2 : L) ≠ 0 := by
    intro h
    apply h2k
    apply e.injective
    simpa only [map_ofNat, map_zero] using h
  obtain ⟨i, hi, tau, hc, hneg, hN⟩ := exists_rotation_norm_data F L f hf h2
  exact lower_from_torus e f hcard h2k iota hiota phi he hphi i hi h2 tau hc hneg hN alpha halpha

end Feit.TrialityUnipotentOddLowerR33
