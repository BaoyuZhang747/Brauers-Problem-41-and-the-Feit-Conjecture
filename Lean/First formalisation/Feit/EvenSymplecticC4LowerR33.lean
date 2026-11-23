import Feit.TrialityUnipotentEvenNormR33

/-! The order-four lower line for the even-symplectic unipotent argument.
The same finite-field trace selects the actual additive matrix parameter;
the word has the full ordinary period f. Carrier geometry remains in the
existing matcher. No upper character or normalization return is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenSymplecticC4LowerR33
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open TrialityUnipotentMatricesR33 TrialityUnipotentEvenNormR33
open FieldPrimeCyclicTwelveMatricesR32 FiniteTorusNormR3
open scoped MatrixGroups

variable {S : Type*} [Group S] [Finite S]

/-- The positive sign uses the original field generator and alpha=1. -/
theorem positive (phi : MulAut S) (u : S) (hu : orderOf u = 4)
    (hfu : phi u = u) (f : ℕ) (hphi : orderOf phi = f) :
    Nonempty (TrialityUnipotentC4LineR32.Data phi u 1 1) := by
  have hw : word phi 1 = SemidirectProduct.inr (generatorAut phi) := rfl
  have hg : generatorAut phi ^ f = 1 := by
    apply Subtype.ext
    change phi ^ f = 1
    rw [← hphi]
    exact pow_orderOf_eq_one phi
  have hp : word phi 1 ^ f = SemidirectProduct.inl (u ^ 0) := by
    rw [hw, ← map_pow, hg, map_one, pow_zero, map_one]
  apply TrialityUnipotentC4LineR32.line_of_word_power
    phi u 1 hu hfu (Commute.one_left u) f 0 hphi hp 1
  simp

/-- Keep the finite Frobenius opaque during the existing word and line constructions. -/
private theorem negative_of_parameter_norm
    {k : Type*} [Field k] [CharP k 2] (sigma0 : k ≃+* k)
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M))
    (f : ℕ) (hphi : orderOf phi = f)
    (hnorm : ∃ c : Multiplicative k,
      normProduct (additiveAut sigma0) f c = Multiplicative.ofAdd (1 : k))
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ c : Multiplicative k, normProduct (additiveAut sigma0) f c = Multiplicative.ofAdd (1 : k) ∧
      word phi ((iota.comp additiveHom) c) ^ f =
        SemidirectProduct.inl (iota (charTwoUnipotent (0 : k)) ^ 2) ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi
        (iota (charTwoUnipotent (0 : k))) ((iota.comp additiveHom) c) alpha) := by
  obtain ⟨hu, hfu, hcomm, hequiv, hone⟩ :=
    original_even (k := k) (S := S) iota hiota phi sigma0 he
  obtain ⟨c, hc⟩ := hnorm
  have hp : word phi ((iota.comp additiveHom) c) ^ f =
      SemidirectProduct.inl (iota (charTwoUnipotent (0 : k)) ^ 2) := by
    rw [word_power phi (additiveAut sigma0) (iota.comp additiveHom) hequiv c f hphi,
      hc, hone]
  refine ⟨c, hc, hp, ?_⟩
  apply TrialityUnipotentC4LineR32.line_of_word_power phi
    (iota (charTwoUnipotent (0 : k))) ((iota.comp additiveHom) c)
    hu hfu (hcomm c) f 2 hphi hp alpha
  simpa only [Complex.I_sq] using halpha

/-- Trace one gives the same negative lower line at the full ordinary period. -/
theorem negative
    {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k]
    [Algebra F k] [CharP k 2]
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (phi : MulAut S)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (sigma (F := F) (k := k)).toRingHom M))
    (f : ℕ) (hf : Module.finrank F k = f) (hphi : orderOf phi = f)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ c : Multiplicative k, normProduct (psi (F := F)) f c = Multiplicative.ofAdd (1 : k) ∧
      word phi ((iota.comp additiveHom) c) ^ f =
        SemidirectProduct.inl (iota (charTwoUnipotent (0 : k)) ^ 2) ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi
        (iota (charTwoUnipotent (0 : k))) ((iota.comp additiveHom) c) alpha) := by
  have hn : ∃ c : Multiplicative k,
      normProduct (psi (F := F)) f c = Multiplicative.ofAdd (1 : k) := by
    rw [← hf]
    exact exists_trace_one_norm (F := F) (k := k)
  exact negative_of_parameter_norm (sigma (F := F) (k := k))
    iota hiota phi he f hphi hn alpha halpha

end Feit.EvenSymplecticC4LowerR33
