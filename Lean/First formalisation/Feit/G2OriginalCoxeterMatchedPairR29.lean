import Feit.G2OriginalCoxeterLowerReturnR29
import Feit.G2OriginalOddMatchedPairR28

/-! Internal composition of the actual original Coxeter lower carrier and
one upper extension with all prescribed returns. The upper premise must be
discharged by the original local-global theorem before manuscript credit.
Both Brauer models are fixed before coefficient automorphisms; the common
quotient line and invertible matrix returns are constructed. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalCoxeterMatchedPairR29
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient CyclicNormCarrier
open G2OriginalCoxeterLowerCarrierR29 G2OriginalCoxeterLowerReturnR29
open G2OriginalOddMatchedPairR28

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
  (n : G2OriginalFixedSixR28.lower sigma recognition) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹)

include A hf in
theorem matched_of_upper
    (chi : Irr (fixed sigma (2 * f)))
    (Z : Irr (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))))
    (hZnormal : ∀ g : fixed sigma (2 * f), Z (SemidirectProduct.inl g) = chi g)
    (alpha : cyclotomicClosureˣ)
    (Y : carrier (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha) →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf n a ha)
        (langElement sigma recognition f hf n a ha))
        (langEquiv sigma recognition f hf n a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l)
    (hYalpha : (Y (generator (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha)) : ℂ) = (alpha : cyclotomicClosure))
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput
      (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : BrauerRealisationInput
      (carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha)))
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 3) tau →
      ∃ ell : Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) ⧸
          normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))))) ∧
        (ell (CyclicAutomorphismAmbient.generator
          (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))) : ℂ) =
            ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f)) chi.realization ⊤) := by
  let phi := automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
  let M := langLower sigma recognition f hf n a ha
  let h := langElement sigma recognition f hf n a ha
  let H := carrier M h
  let R0 := (hBA.realise Z.realization).representation
  let T0 := (hBH.realise (linearIrr Y).realization).representation
  let theta := chi.realization.pullbackOfEquiv (normalEquiv phi).symm
  let lowerChar := lowerAlpha sigma recognition f hf n a ha A.order
  let geo := geometry sigma recognition f hf n a ha A hcard
  have hR : ∀ x : normal phi, (R0.character (x : Ambient phi) : ℂ) = theta.character x := by
    intro x
    obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective x
    calc
      (R0.character (normalEquiv phi g : Ambient phi) : ℂ) =
          Z.realization.character (normalEquiv phi g : Ambient phi) :=
        (hBA.realise Z.realization).affords _
      _ = Z (SemidirectProduct.inl g) := congrFun Z.realization_character _
      _ = chi g := hZnormal g
      _ = theta.character (normalEquiv phi g) := by
        change chi g = chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hT : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (T0.character ⟨(m : Ambient phi), m.property.2⟩ : ℂ) = lowerChar.character m := by
    intro m
    exact ((hBH.realise (linearIrr Y).realization).affords _).trans
      ((congrFun (linearIrr Y).realization_character _).trans
        ((linearIrr_value Y _).trans
          (lower_trace sigma recognition f hf n a ha A.order Y hY m)))
  have hc (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) : (d : Ambient phi) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f (Nat.mul_pos (by decide) hf) A]
    exact d.property
  let P : CyclotomicMatchedPairData (normal phi) H theta (conjugationImage (normal phi)) :=
    cyclotomicMatchedPairOfRepresentations (normal phi) H theta lowerChar geo R0 T0 hR hT
      (1 : Subgroup.centralizer (normal phi : Set (Ambient phi)) →* cyclotomicClosureˣ)
      (by intro d v; rw [hc d, map_one]; simp)
      (by
        intro d v
        have hd : (⟨(d : Ambient phi), geo.centralizer_le d.property⟩ : H) = 1 := Subtype.ext (hc d)
        rw [hd, map_one]
        simp)
      (by
        intro tau hfix
        have hfixK : FixesFieldInCyclotomicClosure (cyclotomicField 3) tau := by
          change FixesFieldInCyclotomicClosure
            (lowerAlpha sigma recognition f hf n a ha A.order).field tau at hfix
          rw [lowerAlpha_field sigma recognition f hf n a ha A.order] at hfix
          exact hfix
        obtain ⟨ell, hZ, hell⟩ := hreturns tau hfixK
        have hline := same_line_return sigma recognition f hf n a ha A.order
          Y hY alpha hYalpha tau hfixK ell hell
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H Z (linearIrr Y) hBA hBH tau ell hZ
          (linear_galois_twist Y (ell.comp ((QuotientGroup.mk' (normal phi)).comp H.subtype))
            hBH tau hline)
        exact ⟨Q⟩)
  exact ⟨{
    ambient := Ambient phi
    normal := normal phi
    lower := H
    normalEquiv := (normalEquiv phi).symm
    actionGroup := conjugationImage (normal phi)
    pair := P
    action_image := G2OriginalFaithfulAmbientR28.action_image sigma f (Nat.mul_pos (by decide) hf) A
  }⟩

end Feit.G2OriginalCoxeterMatchedPairR29
