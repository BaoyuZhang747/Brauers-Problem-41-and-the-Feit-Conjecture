import Feit.IrrGaloisActions
import Feit.PrimitiveHomogeneous
import Feit.CliffordHom

/-! The two fixedness deductions for an arbitrary chosen compositum map.
The map acts on actual character fibers. Its two equivariance premises are
the separate specializations of compositum(iii), not mixed fixedness or an
induced-field conclusion. Full ambient applicability is attached separately. -/
noncomputable section
set_option Elab.async false
namespace Feit.NormalBaseCorrespondenceFixednessR33
open NormalInductionCriterion

section Correspondence
variable {J L N M : Type*} [Group J] [Finite J] [Group L] [Finite L]
  [Group N] [Finite N] [Group M] [Finite M]
  (j : N →* J) (m : M →* L) (theta : Irr N) (alpha : Irr M)

/-- The same bijection and the same coefficient/domain actions reflect mixed equality. -/
theorem mixed_iff
    (E : IrrAbove j theta ≃ IrrAbove m alpha)
    (hJ : BrauerRealisationInput J) (hL : BrauerRealisationInput L)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : MulAut J) (b : MulAut L)
    (hg : ∀ x : IrrAbove j theta, ∃ y : IrrAbove j theta,
      y.val = Irr.galoisConjugate hJ sigma x.val ∧
      (E y).val = Irr.galoisConjugate hL sigma (E x).val)
    (hd : ∀ x : IrrAbove j theta, ∃ y : IrrAbove j theta,
      y.val = Irr.domainConjugate a x.val ∧
      (E y).val = Irr.domainConjugate b (E x).val)
    (x : IrrAbove j theta) :
    Irr.galoisConjugate hL sigma (E x).val = Irr.domainConjugate b (E x).val ↔
      Irr.galoisConjugate hJ sigma x.val = Irr.domainConjugate a x.val := by
  obtain ⟨xg, hxg, heg⟩ := hg x
  obtain ⟨xd, hxd, hed⟩ := hd x
  constructor
  · intro h
    have he : E xg = E xd := Subtype.ext (heg.trans (h.trans hed.symm))
    exact hxg.symm.trans ((congrArg Subtype.val (E.injective he)).trans hxd)
  · intro h
    have he : xg = xd := Subtype.ext (hxg.trans (h.trans hxd.symm))
    exact heg.symm.trans ((congrArg (fun y => (E y).val) he).trans hed)

end Correspondence

/-- Equality of the actual coefficient and domain transforms is pointwise mixed fixedness. -/
theorem galois_domain_iff {J : Type*} [Group J] [Finite J]
    (hJ : BrauerRealisationInput J)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : MulAut J) (x : Irr J) :
    Irr.galoisConjugate hJ sigma x = Irr.domainConjugate a x ↔
      ∀ g, sigma (x.closureValue g) = x.closureValue (a g) := by
  constructor
  · intro h g
    have he := congrArg (fun y : Irr J => y.closureValue g) h
    simpa only [Irr.closureValue_galoisConjugate, Irr.closureValue_domainConjugate] using he
  · intro h
    apply Irr.ext
    intro g
    rw [Irr.galoisConjugate_apply, Irr.domainConjugate_apply]
    exact (congrArg (fun z : cyclotomicClosure => (z : ℂ)) (h g)).trans
      (Irr.closureValue_coe x (a g))

/-- Existing projective-extension covariance gives invariance of its normal trace. -/
theorem normal_character_invariant {L W : Type*} [Group L]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (M : Subgroup L) [M.Normal] (rho : Representation ℂ M W)
    (P : CliffordHom.Extension M rho) (alpha : OrdinaryIrreducibleCharacter M)
    (haff : rho.character = alpha.character) (g : L) (n : M) :
    alpha.character (normalConjugation M g n) = alpha.character n := by
  let E : Representation.Equiv rho (rho.comp (normalConjugation M g).toMonoidHom) :=
    Representation.Equiv.mk (P.projective g⁻¹) (by
      intro t
      ext w
      have ht : MulAut.conjNormal g⁻¹ t = normalConjugation M g t := by
        apply Subtype.ext
        change g⁻¹ * (t : L) * (g⁻¹)⁻¹ = g⁻¹ * (t : L) * g
        rw [inv_inv]
      change P.projective g⁻¹ (rho t w) =
        rho (normalConjugation M g t) (P.projective g⁻¹ w)
      simpa only [ht] using P.covariance g⁻¹ t w)
  have he := congrFun (Representation.char_iso E) n
  change rho.character n = rho.character (normalConjugation M g n) at he
  rw [haff] at he
  exact he.symm

/-- A centralizing domain action cannot hide movement of the lower normal field. -/
theorem mixed_forces_normal_field {L : Type*} [Group L] [Finite L]
    (M : Subgroup L) [M.Normal]
    (beta : OrdinaryIrreducibleCharacter L) (alpha : OrdinaryIrreducibleCharacter M)
    (hAbove : ∃ f : Representation.IntertwiningMap alpha.representation
      (beta.representation.comp M.subtype), f ≠ 0)
    (hinv : ∀ g : L, ∀ n : M,
      alpha.character (normalConjugation M g n) = alpha.character n)
    (a : MulAut L) (ha : ∀ n : M, a (n : L) = n)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hmixed : ∀ g, sigma (beta.closureCharacter g) = beta.closureCharacter (a g)) :
    FixesFieldInCyclotomicClosure alpha.field sigma := by
  obtain ⟨r, hr, hres⟩ :=
    PrimitiveHomogeneous.homogeneous_of_invariant_constituent M beta alpha hAbove hinv
  have hclosure (n : M) : beta.closureCharacter (n : L) =
      (r : cyclotomicClosure) * alpha.closureCharacter n := by
    apply Subtype.ext
    exact hres n
  apply (alpha.fixes_field_iff_fixes_closureCharacter sigma).mpr
  intro n
  have he := hmixed (n : L)
  rw [ha n, hclosure, map_mul, map_natCast] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne') he

end Feit.NormalBaseCorrespondenceFixednessR33
