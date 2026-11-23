import Feit.TrialityUnipotentC4LineR32

/-! Ordinary-period norm and line attachment for odd classical groups.
The parameter norm is a previously proved internal torus result. The period
is f, including f=1, and no triality factor of three is introduced. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddClassicalC4LowerR34
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open FiniteTorusNormR3

variable {D T : Type*} [Group D] [Finite D] [CommGroup T]

/-- Attach the genuine norm solution and same prescribed alpha to period f. -/
theorem negative_from_norm (phi : MulAut D) (psi : MulAut T) (e : T →* D)
    (f : ℕ) (hphi : orderOf phi = f)
    (he : ∀ t, e (psi t) = phi (e t))
    (u : D) (hu : orderOf u = 4) (hfu : phi u = u)
    (hcomm : ∀ t, Commute (e t) u) (z : T) (hz : psi z = z)
    (hez : e z = u ^ 2)
    (hnorm : ∀ y : T, psi y = y → ∃ x : T, normProduct psi f x = y)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ x : T, normProduct psi f x = z ∧
      word phi (e x) ^ f = SemidirectProduct.inl (u ^ 2) ∧
      CyclicNormCarrier.carrier (lower phi u) (word phi (e x)) ⊓ normal phi = lower phi u ∧
      normal phi ⊔ CyclicNormCarrier.carrier (lower phi u) (word phi (e x)) = ⊤ ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi u (e x) alpha) := by
  obtain ⟨x, hx⟩ := hnorm z hz
  have hp : word phi (e x) ^ f = SemidirectProduct.inl (u ^ 2) := by
    rw [word_power phi psi e he x f hphi, hx, hez]
  have hc := word_centralizes phi u (e x) hfu (hcomm x)
  have hper : CyclicNormCarrier.period (normal phi) (word phi (e x)) = f := by
    change orderOf (QuotientGroup.mk' (normal phi) (word phi (e x))) = f
    rw [quotient_word, generator_order, hphi]
  have hmem : word phi (e x) ^ CyclicNormCarrier.period (normal phi) (word phi (e x)) ∈
      lower phi u := by
    rw [hper, hp]
    simpa only [map_pow] using (lower phi u).pow_mem
      (Subgroup.mem_zpowers (SemidirectProduct.inl u : Ambient phi)) 2
  have hgen : Subgroup.zpowers (QuotientGroup.mk' (normal phi) (word phi (e x))) = ⊤ := by
    rw [quotient_word]
    exact top_unique (fun a _ => generator_spans phi a)
  refine ⟨x, hx, hp,
    CyclicNormCarrier.intersection (normal phi) (lower phi u) (word phi (e x))
      (lower_le_normal phi u) hc hmem,
    CyclicNormCarrier.ambient_cover (normal phi) (lower phi u) (word phi (e x)) hgen, ?_⟩
  apply TrialityUnipotentC4LineR32.line_of_word_power phi u (e x) hu hfu (hcomm x)
    f 2 hphi hp alpha
  simpa only [Complex.I_sq] using halpha

/-- The positive case uses the literal field generator and alpha=1. -/
theorem positive (phi : MulAut D) (u : D) (hu : orderOf u = 4)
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
  apply TrialityUnipotentC4LineR32.line_of_word_power phi u 1 hu hfu (Commute.one_left u)
    f 0 hphi hp 1
  simp

end Feit.OddClassicalC4LowerR34
