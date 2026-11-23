import Feit.LangNormCarrier

/-! Literal geometry for the same E6 Lang witness.  The point fixed by
gamma * phi^f is kept distinct from an untwisted fixed-point group.
The semidirect power retains its actual right coordinate. -/

noncomputable section
namespace Feit.E6OriginalCarrierGeometryR38

section Points
variable {X : Type*} [Group X]

/-- The actual lift is fixed by the composite defining the finite group. -/
theorem lift_twisted_fixed (F : X →* X) (tau : X →* X)
    (f : ℕ) (b c : X) (hLang : b⁻¹ * F^[f] b = c⁻¹)
    (hFc : F c = c) (htb : tau b = b)
    (htF : ∀ x, tau (F x) = F (tau x)) :
    tau (F^[f] (LangNormCarrier.lift F b)) = LangNormCarrier.lift F b := by
  rw [LangNormCarrier.lift_fixed F f b c hLang hFc]
  simp only [LangNormCarrier.lift, map_mul, map_inv, htb, htF, htb]

/-- Conjugation uses the same witness and the original commuting cyclic element. -/
theorem conjugate_twisted_fixed (F : X →* X) (tau : X →* X)
    (f : ℕ) (b c a : X) (hLang : b⁻¹ * F^[f] b = c⁻¹)
    (hFa : F a = a) (hca : Commute c a)
    (htb : tau b = b) (hta : tau a = a) :
    tau (F^[f] (b * a * b⁻¹)) = b * a * b⁻¹ := by
  rw [LangNormCarrier.conjugate_fixed F f b c hLang a hFa hca]
  simp only [map_mul, map_inv, htb, hta]

/-- The same central quotient transports the given Lang equation. -/
theorem map_lang {Y : Type*} [Group Y]
    (F : X →* X) (Fbar : Y →* Y) (pi : X →* Y)
    (hpi : ∀ x, pi (F x) = Fbar (pi x))
    (f : ℕ) (b c : X) (hLang : b⁻¹ * F^[f] b = c⁻¹) :
    (pi b)⁻¹ * Fbar^[f] (pi b) = (pi c)⁻¹ := by
  have hi (n : ℕ) : pi (F^[n] b) = Fbar^[n] (pi b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        pi (F^[n + 1] b) = pi (F (F^[n] b)) :=
          congrArg pi (Function.iterate_succ_apply' F n b)
        _ = Fbar (pi (F^[n] b)) := hpi _
        _ = Fbar (Fbar^[n] (pi b)) := congrArg Fbar ih
        _ = Fbar^[n + 1] (pi b) :=
          (Function.iterate_succ_apply' Fbar n (pi b)).symm
  simpa only [map_mul, map_inv, hi] using congrArg pi hLang

end Points

section Ambient
variable {X D Q : Type*} [Group X] [Group D] [Group Q]

/-- Both coordinates of the actual semidirect power, without killing its outer part. -/
theorem power_coordinates (F : X →* X) (action : Q →* MulAut D)
    (i : D →* X) (phi : Q) (hcompat : ∀ d, i (action phi d) = F (i d))
    (f : ℕ) (b c : X) (hLang : b⁻¹ * F^[f] b = c⁻¹)
    (g : D) (hg : i g = LangNormCarrier.lift F b) :
    i (((⟨g, phi⟩ : D ⋊[action] Q) ^ f).left) = b * c * b⁻¹ ∧
    ((⟨g, phi⟩ : D ⋊[action] Q) ^ f).right = phi ^ f := by
  constructor
  · rw [LangNormCarrier.semidirect_power_left F action i phi hcompat, hg]
    exact LangNormCarrier.norm_lift F f b c hLang
  · exact map_pow (SemidirectProduct.rightHom : D ⋊[action] Q →* Q) _ f

/-- The power equals the same conjugated cyclic element times its actual outer power. -/
theorem power (F : X →* X) (action : Q →* MulAut D)
    (i : D →* X) (hi : Function.Injective i) (phi : Q)
    (hcompat : ∀ d, i (action phi d) = F (i d))
    (f : ℕ) (b c : X) (hLang : b⁻¹ * F^[f] b = c⁻¹)
    (g cprime : D) (hg : i g = LangNormCarrier.lift F b)
    (hcprime : i cprime = b * c * b⁻¹) :
    (⟨g, phi⟩ : D ⋊[action] Q) ^ f =
      SemidirectProduct.inl cprime * SemidirectProduct.inr (phi ^ f) := by
  obtain ⟨hl, hr⟩ := power_coordinates F action i phi hcompat f b c hLang g hg
  apply SemidirectProduct.ext
  · simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one,
      MulAut.one_apply, mul_one] using hi (hl.trans hcprime.symm)
  · simpa only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul] using hr

/-- The same semidirect lift centralizes a conjugated prime-fixed element. -/
theorem commutes_conjugated (F : X →* X) (action : Q →* MulAut D)
    (i : D →* X) (hi : Function.Injective i) (phi : Q)
    (hcompat : ∀ d, i (action phi d) = F (i d))
    (b a : X) (hFa : F a = a) (g aD : D)
    (hg : i g = LangNormCarrier.lift F b) (haD : i aD = b * a * b⁻¹) :
    Commute (⟨g, phi⟩ : D ⋊[action] Q) (SemidirectProduct.inl aD) := by
  have hc := LangNormCarrier.lift_conjugates_fixed F b a hFa
  have he : i g * F (i aD) = i aD * i g := by
    rw [hg, haD]
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      congrArg (fun x => x * LangNormCarrier.lift F b) hc
  change (⟨g, phi⟩ : D ⋊[action] Q) * SemidirectProduct.inl aD =
    SemidirectProduct.inl aD * ⟨g, phi⟩
  apply SemidirectProduct.ext
  · change g * action phi aD = aD * action 1 g
    rw [map_one, MulAut.one_apply]
    apply hi
    simpa only [map_mul, hcompat] using he
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      mul_one, one_mul]

/-- A graph-fixed left coordinate commutes with the same commuting outer actor. -/
theorem commutes_outer (action : Q →* MulAut D) (g : D) (phi gamma : Q)
    (houter : Commute phi gamma) (hfixed : action gamma g = g) :
    Commute (⟨g, phi⟩ : D ⋊[action] Q) (SemidirectProduct.inr gamma) := by
  change (⟨g, phi⟩ : D ⋊[action] Q) * SemidirectProduct.inr gamma =
    SemidirectProduct.inr gamma * ⟨g, phi⟩
  apply SemidirectProduct.ext
  · change g * action phi 1 = 1 * action gamma g
    simp only [map_one, hfixed, mul_one, one_mul]
  · exact houter.eq

/-- The diagonal factor is normalized by its actual power action, not centralized. -/
theorem diagonal_conjugation (action : Q →* MulAut D) (g delta : D)
    (phi : Q) (p : ℕ) (hfixed : action phi delta = delta ^ p)
    (hc : Commute g delta) :
    (⟨g, phi⟩ : D ⋊[action] Q) * SemidirectProduct.inl delta *
      (⟨g, phi⟩ : D ⋊[action] Q)⁻¹ = SemidirectProduct.inl (delta ^ p) := by
  have he : (⟨g, phi⟩ : D ⋊[action] Q) * SemidirectProduct.inl delta =
      SemidirectProduct.inl (delta ^ p) * ⟨g, phi⟩ := by
    apply SemidirectProduct.ext
    · change g * action phi delta = delta ^ p * action 1 g
      rw [hfixed, map_one, MulAut.one_apply]
      exact (hc.pow_right p).eq
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        mul_one, one_mul]
  rw [he, mul_assoc, mul_inv_cancel, mul_one]

end Ambient
end Feit.E6OriginalCarrierGeometryR38
