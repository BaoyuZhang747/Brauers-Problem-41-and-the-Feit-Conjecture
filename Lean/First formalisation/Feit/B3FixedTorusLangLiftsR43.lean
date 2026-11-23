import Feit.B3FaithfulNormLiftsR43
import Feit.LangNormCarrier

/-!
The missing norm-domain connection for `b3_small_rank.tex`, lines 68--76.
The source input is Lang surjectivity for the f-th Frobenius on the SAME
commutative algebraic torus point group. Its f-fixed subgroup is constructed
literally. Existing LangNormCarrier proves the fixedness and telescoping;
the required norm surjectivity is a deduction, not a source assumption.

Instantiating the point group with the manuscript's connected restriction-
of-scalars torus and supplying its actual embedding/Frobenius dictionary
remain explicit source/application obligations. Lang theory is reused.
-/

noncomputable section
namespace Feit.B3FixedTorusLangLiftsR43

open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable {T : Type*} [CommGroup T] (psi : MulAut T)

theorem twistedProduct_eq_normProduct (g : T) (n : ℕ) :
    LangNormCarrier.twistedProduct psi.toMonoidHom g n = normProduct psi n g := by
  induction n with
  | zero => simp [LangNormCarrier.twistedProduct]
  | succ n ih =>
    rw [LangNormCarrier.twistedProduct, normProduct_succ, ih, aut_pow_apply]
    simp only [MulEquiv.coe_toMonoidHom]

variable (f : ℕ)
  (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ f) b = t)

include hLang in
/-- The Lang witness gives an element of the actual f-fixed torus, whose
norm is the prescribed prime-fixed element. -/
theorem exists_fixed_norm (d : T) (hd : psi d = d) :
    ∃ g : fixedTorus psi f, normProduct psi f g.val = d := by
  obtain ⟨b, hb⟩ := hLang d⁻¹
  have hb' : b⁻¹ * psi.toMonoidHom^[f] b = d⁻¹ := by
    simpa only [aut_pow_apply, MulEquiv.coe_toMonoidHom] using hb
  let g := LangNormCarrier.lift psi.toMonoidHom b
  have hg : g ∈ fixedTorus psi f :=
    LangNormCarrier.lift_fixed psi.toMonoidHom f b d hb' hd
  refine ⟨⟨g, hg⟩, ?_⟩
  rw [← twistedProduct_eq_normProduct]
  exact LangNormCarrier.norm_lift_of_commute psi.toMonoidHom f b d hb'
    (Commute.all b d)

theorem fixed_power_val (n : ℕ) (g : fixedTorus psi f) :
    (((torusAutomorphism psi f) ^ n) g).val = (psi ^ n) g.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, torusAutomorphism_val, ih,
      pow_succ', MulAut.mul_apply]

theorem fixed_norm_val (n : ℕ) (g : fixedTorus psi f) :
    (normProduct (torusAutomorphism psi f) n g).val = normProduct psi n g.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [normProduct_succ, normProduct_succ]
    change (normProduct (torusAutomorphism psi f) n g).val *
      (((torusAutomorphism psi f) ^ n) g).val = _
    rw [ih, fixed_power_val]

include hLang in
/-- The norm input of the native B3 bridge is obtained on exactly T^(F^f),
with F restricted to that group, from the cited Lang map on T. -/
theorem fixed_norm_surjective (d : fixedTorus psi f)
    (hd : torusAutomorphism psi f d = d) :
    ∃ g : fixedTorus psi f, normProduct (torusAutomorphism psi f) f g = d := by
  have hd' : psi d.val = d.val := congrArg Subtype.val hd
  obtain ⟨g, hg⟩ := exists_fixed_norm psi f hLang d.val hd'
  refine ⟨g, Subtype.ext ?_⟩
  rw [fixed_norm_val]
  exact hg

include hLang in
/-- All three original candidate-lift clauses, now with no norm-surjectivity
premise: only the precise Lang map and actual torus/Frobenius embeddings. -/
theorem exists_original_lift
    {A : Type*} [Group A] (iota : fixedTorus psi f →* A) (phi : A)
    (hF : ∀ t, phi * iota t = iota (torusAutomorphism psi f t) * phi)
    (N M : Subgroup A) [N.Normal]
    (hTN : ∀ t, iota t ∈ N)
    (hTM : ∀ t, iota t ∈ Subgroup.centralizer (M : Set A))
    (hphiM : phi ∈ Subgroup.centralizer (M : Set A))
    (m : ℕ) (hphi : phi ^ f = 1)
    (d : fixedTorus psi f) (hd : torusAutomorphism psi f d = d) (j : ℕ) :
    ∃ g : fixedTorus psi f,
      QuotientGroup.mk' N (iota g * phi) = QuotientGroup.mk' N phi ∧
      iota g * phi ∈ Subgroup.centralizer (M : Set A) ∧
      (iota g * phi) ^ f = iota d ^ (m * j) := by
  exact B3FaithfulNormLiftsR43.exists_lift (torusAutomorphism psi f) iota phi hF
    N M hTN hTM hphiM f m hphi d hd (fixed_norm_surjective psi f hLang) j

end Feit.B3FixedTorusLangLiftsR43
