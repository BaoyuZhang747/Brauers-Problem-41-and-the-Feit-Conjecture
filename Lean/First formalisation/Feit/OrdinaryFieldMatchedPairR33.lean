import Feit.FieldCyclicTwelveLowerR32
import Feit.F4CoxeterMatchedPairR30

/-! The ordinary-period common upper and the SAME Lang lower construct the
actual matched pair. Its lower character is retained explicitly, so its
faithfulness and exact field survive the original manuscript assembly.
The upper-return hypothesis is internal and is discharged by the original
HC/local-global caller; it is never a cited input. -/
noncomputable section
namespace Feit.OrdinaryFieldMatchedPairR33
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open FieldCyclicTwelveLowerR32 G2OriginalOddMatchedPairR28

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < f)
  [Fintype (fixed sigma (f))]
  (L0 : Subgroup X) [Finite L0] [IsCyclic L0]
  (hL0 : ∀ l : L0, sigma l.val = l.val) (n : L0) (a : X)
  (ha : a⁻¹ * sigma^[f] a = (n : X)⁻¹)
  (horder : orderOf (automorphism sigma f hr) = f)
  (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (automorphism sigma f hr)))

theorem lowerCharacter_injective (lambda : L0 →* ℂˣ) (hb : Function.Injective lambda) :
    Function.Injective (lowerCharacter sigma f hr L0 hL0 n a ha horder lambda).character := by
  intro x y h
  apply (intersectionEquiv sigma f hr L0 hL0 n a ha horder).injective
  apply (lowerEquiv sigma f hr L0 hL0 n a ha).symm.injective
  apply hb
  apply Units.ext
  simpa only [lowerCharacter, OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, beta] using h

include horder hfaith in
theorem matched_of_same_upper
    (chi : Irr (fixed sigma (f)))
    (Z : Irr (Ambient (automorphism sigma f hr)))
    (hZnormal : ∀ g : fixed sigma (f), Z (SemidirectProduct.inl g) = chi g)
    (lambda : L0 →* ℂˣ) (hb : Function.Injective lambda)
    (alpha : cyclotomicClosureˣ)
    (Y : carrier sigma f hr L0 hL0 n a ha →* ℂˣ)
    (hY : ∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma f hr L0 hL0 n a ha) (element sigma f hr L0 hL0 n a ha))
        (lowerEquiv sigma f hr L0 hL0 n a ha l)) = lambda l)
    (hYalpha : (Y (CyclicNormCarrier.generator (lower sigma f hr L0 hL0 n a ha)
      (element sigma f hr L0 hL0 n a ha)) : ℂ) = (alpha : cyclotomicClosure))
    (hcard : Nat.card L0 ≠ 1)
    (hBA : BrauerRealisationInput (Ambient (automorphism sigma f hr)))
    (hBH : BrauerRealisationInput (carrier sigma f hr L0 hL0 n a ha))
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField (Nat.card L0)) tau →
      ∃ ell : Ambient (automorphism sigma f hr) ⧸
          normal (automorphism sigma f hr) →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism sigma f hr)))) ∧
        (ell (CyclicAutomorphismAmbient.generator (automorphism sigma f hr)) : ℂ) =
          ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ P : CyclotomicMatchedPairData (normal (automorphism sigma f hr))
      (carrier sigma f hr L0 hL0 n a ha)
      (chi.realization.pullbackOfEquiv (normalEquiv (automorphism sigma f hr)).symm)
      (conjugationImage (normal (automorphism sigma f hr))),
      P.alpha = lowerCharacter sigma f hr L0 hL0 n a ha horder lambda := by
  let phi := automorphism sigma f hr
  let H := carrier sigma f hr L0 hL0 n a ha
  let R0 := (hBA.realise Z.realization).representation
  let T0 := (hBH.realise (linearIrr Y).realization).representation
  let theta := chi.realization.pullbackOfEquiv (normalEquiv phi).symm
  let lowerChar := lowerCharacter sigma f hr L0 hL0 n a ha horder lambda
  let geo := geometry sigma f hr L0 hL0 n a ha horder hfaith hcard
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
          (lower_trace sigma f hr L0 hL0 n a ha horder lambda Y hY m)))
  have hc (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) : (d : Ambient phi) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← FieldCyclicTwelveLowerR32.centralizer_eq_bot sigma f hr hfaith]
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
        have hfixK : FixesFieldInCyclotomicClosure (cyclotomicField (Nat.card L0)) tau := by
          change FixesFieldInCyclotomicClosure
            (lowerCharacter sigma f hr L0 hL0 n a ha horder lambda).field tau at hfix
          rw [lowerCharacter_field sigma f hr L0 hL0 n a ha horder lambda hb] at hfix
          exact hfix
        obtain ⟨ell, hZ, hell⟩ := hreturns tau hfixK
        have hline := same_line_return sigma f hr L0 hL0 n a ha horder
          lambda hb Y hY alpha hYalpha tau hfixK ell hell
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H Z (linearIrr Y) hBA hBH tau ell hZ
          (linear_galois_twist Y (ell.comp ((QuotientGroup.mk' (normal phi)).comp H.subtype))
            hBH tau hline)
        exact ⟨Q⟩)
  exact ⟨P, rfl⟩

end Feit.OrdinaryFieldMatchedPairR33
