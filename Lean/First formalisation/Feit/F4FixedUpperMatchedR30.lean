import Feit.G2OriginalOddMatchedPairR28
import Feit.CyclotomicComplexAutomorphismR25

/-! Assemble the actual F4 principal upper extension and the SAME C8 lower
line into the manuscript relation. Both Brauer models are chosen before
every coefficient automorphism. The common quotient character is trivial;
its two matrix intertwiners are derived by the accepted return theorem. -/
noncomputable section
namespace Feit.F4FixedUpperMatchedR30
open CyclicAutomorphismAmbient
open G2OriginalOddMatchedPairR28 (linearIrr linearIrr_value linear_galois_twist)

variable {S : Type*} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S)
  (R : Representation ℂ (Ambient phi) (Fin chi.realization.degree → ℂ))
  (hirr : Representation.IsIrreducible R)

def upper : Irr (Ambient phi) :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation R hirr)

theorem upper_value (a : Ambient phi) : upper phi chi R hirr a = R.character a :=
  congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character R hirr) a

theorem upper_normal
    (hR : ∀ g, R (SemidirectProduct.inl g) = chi.realization.representation g) (g : S) :
    upper phi chi R hirr (SemidirectProduct.inl g) = chi g := by
  rw [upper_value]
  change LinearMap.trace ℂ _ (R (SemidirectProduct.inl g)) = chi g
  rw [hR]
  exact congrFun chi.realization_character g

theorem upper_fixed
    (hR : ∀ (s : ℂ ≃+* ℂ), (∀ z : ℂ, z ∈ cyclotomicField 8 → s z = z) →
      ∀ a, s (R.character a) = R.character a)
    (hB : BrauerRealisationInput (Ambient phi))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure (cyclotomicField 8) tau) :
    Irr.galoisConjugate hB tau (upper phi chi R hirr) = upper phi chi R hirr := by
  obtain ⟨delta, hagree⟩ := CyclotomicComplexAutomorphismR25.exists_extension tau
  have hdelta (z : ℂ) (hz : z ∈ cyclotomicField 8) : delta z = z := by
    let w : cyclotomicClosure := ⟨z, cyclotomicField_le_closure (by decide : 0 < 8) hz⟩
    exact (hagree w).trans (congrArg (fun t : cyclotomicClosure => (t : ℂ)) (hfix w hz))
  apply Irr.ext
  intro a
  rw [Irr.galoisConjugate_apply]
  calc
    (tau ((upper phi chi R hirr).closureValue a) : ℂ) =
        delta (upper phi chi R hirr a) := by
      rw [← hagree, Irr.closureValue_coe]
    _ = upper phi chi R hirr a := by rw [upper_value, hR delta hdelta]

variable (H : Subgroup (Ambient phi))
  (alpha : OrdinaryIrreducibleCharacter (normal phi ⊓ H : Subgroup (Ambient phi)))
  (Y : H →* ℂˣ)
  (geo : MatchedPairGeometry (normal phi) H)
  (hcentral : Subgroup.centralizer (normal phi : Set (Ambient phi)) = ⊥)
  (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput H)

include hirr geo hcentral hBA hBH in
theorem exists_realization
    (hRnormal : ∀ g, R (SemidirectProduct.inl g) = chi.realization.representation g)
    (hRfixed : ∀ (s : ℂ ≃+* ℂ), (∀ z : ℂ, z ∈ cyclotomicField 8 → s z = z) →
      ∀ a, s (R.character a) = R.character a)
    (hYnormal : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (Y ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m)
    (hfield : alpha.field = cyclotomicField 8)
    (hYfixed : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 8) tau →
        LinearCharacterGalois.coefficient tau Y = Y)
    (C : Subgroup (MulAut S))
    (hImage : (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom = C) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization C) := by
  let Z := upper phi chi R hirr
  let R0 := (hBA.realise Z.realization).representation
  let T0 := (hBH.realise (linearIrr Y).realization).representation
  let theta := chi.realization.pullbackOfEquiv (normalEquiv phi).symm
  have hR : ∀ n : normal phi, (R0.character (n : Ambient phi) : ℂ) = theta.character n := by
    intro n
    obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
    calc
      (R0.character (normalEquiv phi g : Ambient phi) : ℂ) =
          Z.realization.character (normalEquiv phi g : Ambient phi) :=
        (hBA.realise Z.realization).affords _
      _ = Z (SemidirectProduct.inl g) := congrFun Z.realization_character _
      _ = chi g := upper_normal phi chi R hirr hRnormal g
      _ = theta.character (normalEquiv phi g) := by
        change chi g = chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hT : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (T0.character ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m := by
    intro m
    exact ((hBH.realise (linearIrr Y).realization).affords _).trans
      ((congrFun (linearIrr Y).realization_character _).trans
        ((linearIrr_value Y _).trans (hYnormal m)))
  have hc (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) : d.val = 1 :=
    Subgroup.mem_bot.mp (hcentral ▸ d.property)
  let P : CyclotomicMatchedPairData (normal phi) H theta (conjugationImage (normal phi)) :=
    cyclotomicMatchedPairOfRepresentations (normal phi) H theta alpha geo R0 T0 hR hT
      (1 : Subgroup.centralizer (normal phi : Set (Ambient phi)) →* cyclotomicClosureˣ)
      (by intro d v; rw [hc d, map_one]; simp)
      (by
        intro d v
        have hd : (⟨d.val, geo.centralizer_le d.property⟩ : H) = 1 := Subtype.ext (hc d)
        rw [hd, map_one]
        simp)
      (by
        intro tau hfix
        have hfixK : FixesFieldInCyclotomicClosure (cyclotomicField 8) tau := by
          rwa [hfield] at hfix
        let ell : Ambient phi ⧸ normal phi →* ℂˣ := 1
        have hu := upper_fixed phi chi R hirr hRfixed hBA tau hfixK
        have hy := linear_galois_twist Y
          (ell.comp ((QuotientGroup.mk' (normal phi)).comp H.subtype)) hBH tau (by
            change LinearCharacterGalois.coefficient tau Y = (1 : H →* ℂˣ) * Y
            exact (hYfixed tau hfixK).trans (one_mul Y).symm)
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H Z (linearIrr Y) hBA hBH tau ell (by simpa [ell] using hu) hy
        exact ⟨Q⟩)
  exact ⟨{
    ambient := Ambient phi
    normal := normal phi
    lower := H
    normalEquiv := (normalEquiv phi).symm
    actionGroup := conjugationImage (normal phi)
    pair := P
    action_image := hImage
  }⟩

end Feit.F4FixedUpperMatchedR30
