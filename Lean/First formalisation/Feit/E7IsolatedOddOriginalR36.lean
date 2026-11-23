import Feit.E7IsolatedJordanTransportR36
import Feit.F4IsolatedNonsplitFieldR34

/-! Odd f in the original E7 isolated series.  The SAME canonical Jordan
data first derives rationality and invariance in the chosen model.  A literal
inner-transport equation transfers invariance to the standard field generator;
no order-f assertion is imposed on the twisted-model representative.  The
retained generic odd-duality/complement endpoint then supplies the relation. -/
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace Feit.E7IsolatedOddOriginalR36
open CyclicAutomorphismAmbient

theorem two_pow_odd_mod_three (f : ℕ) (hf : Odd f) : 2 ^ f % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hf
  norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]

theorem exists_original_odd
    {T D I U W : Type*} [Group T] [Fintype T] [Nontrivial T]
    [Group D] [Group W] [Fintype W]
    (s : D) (hs : orderOf s = 3) (phiModel phi : MulAut T)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phiModel 3 (fun _ : I => (0, 0)))
    (n : D) (hn : n * s * n⁻¹ = s⁻¹)
    (unipotent : I → Irr (Subgroup.centralizer ({s} : Set D)))
    (hrational : ∀ i x, ∃ q : ℚ, unipotent i x = (q : ℂ))
    (cover : U → Subgroup.centralizer ({s} : Set D))
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rho : I → Irr W) (R : W → U → ℂ) (scale : I → ℂ) (z : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rho i (w * z) * R w x)
    (p : W) (hpz : Commute p z) (opposition field : U → U)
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
    (hparameter : J.fieldParameter = s⁻¹)
    (c : T) (hmodel : phiModel = MulAut.conj c * phi)
    (f : ℕ) (hf : Odd f) (Aut : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) (i : I) :
    ∃ X : Irr (Ambient phi),
      (∀ g : T, X (SemidirectProduct.inl g) = J.character s i g) ∧ X.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization T (J.character s i).realization
          (characterStabilizer (J.character s i)), Q.pair.alpha.field = ⊥ := by
  obtain ⟨hrat, hinvModel⟩ :=
    E7IsolatedJordanTransportR36.rational_and_field_invariant s hs phiModel
      (fun _ : I => (0, 0)) J n hn unipotent hrational cover hres rho R scale z
      hformula p hpz opposition field hopposition hoppositionR hfield hfieldR
      hcoefficient hidentity hchoice hparameter
  have hinv : ∀ g : T, J.character s i (phi g) = J.character s i g := by
    intro g
    have he := congrArg (fun a : MulAut T => a g) hmodel
    change phiModel g = c * phi g * c⁻¹ at he
    have h : J.character s i (c * phi g * c⁻¹) = J.character s i g :=
      (congrArg (fun x : T => J.character s i x) he).symm.trans (hinvModel i g)
    simpa only [Irr.apply_conj] using h
  have hRat : ∀ g : T, ∃ q : ℚ, J.character s i g = (q : ℂ) := by
    intro g
    have hv := hrat i (mem_characterField (J.character s i : T → ℂ) g)
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hv
    exact ⟨q, by simpa using hq.symm⟩
  have hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi) := by
    rw [G2OriginalIsolatedOddR29.action_eq phi f Aut]
    exact Aut.equivalence.injective
  obtain ⟨X, hX, hXfield, Q, hQfield⟩ :=
    F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field phi 2 f 3 Aut.order
      hfaithful (J.character s i) hRat hinv hBA hBH (Or.inl rfl)
      (two_pow_odd_mod_three f hf)
  have himage : (CyclicLiftSourceTransportR14.action phi).range =
      characterStabilizer (J.character s i) := by
    calc
      _ = ⊤ := by
        rw [G2OriginalIsolatedOddR29.action_eq phi f Aut]
        exact MonoidHom.range_eq_top.mpr Aut.equivalence.surjective
      _ = characterStabilizer (J.character s i) :=
        (G2OriginalIsolatedOddR29.stabilizer_eq_top phi f Aut (J.character s i) hinv).symm
  refine ⟨X, hX, hXfield, ?_⟩
  rw [← himage]
  exact ⟨Q, hQfield⟩

end Feit.E7IsolatedOddOriginalR36
