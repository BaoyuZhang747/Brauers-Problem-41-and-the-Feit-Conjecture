import Feit.G2OriginalScalarComplementR28
import Feit.G2OriginalEqualScalarUpperR28
import Feit.G2OriginalMixedScalarUpperR28

/-! Actual matched pairs for all four scalar principal characters. The lower
group is the pure outer complement and its character is literally trivial.
Both Brauer models are fixed before coefficient automorphisms. The prescribed
original realization and the exact inertia group are retained throughout. -/
noncomputable section
namespace Feit.G2OriginalScalarMatchedPairR28
open CyclicAutomorphismAmbient G2OriginalScalarComplementR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28

section Helpers
variable {G : Type*} [Group G] [Finite G]

def trivialCharacter : OrdinaryIrreducibleCharacter G :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter (1 : G →* ℂˣ)

theorem trivialCharacter_value (g : G) : (trivialCharacter (G := G)).character g = 1 := by
  simp [trivialCharacter]

theorem trivialCharacter_field : (trivialCharacter (G := G)).field = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply characterField_le_iff.mpr
  intro g
  rw [trivialCharacter_value]
  exact one_mem _

theorem rational_galois_fixed (U : Irr G) (hU : ∀ g, ∃ c : ℚ, U g = (c : ℂ))
    (hB : BrauerRealisationInput G) (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Irr.galoisConjugate hB tau U = U := by
  ext g
  rw [Irr.galoisConjugate_apply]
  obtain ⟨c, hc⟩ := hU g
  have hv : U.closureValue g = algebraMap ℚ cyclotomicClosure c := by
    apply Subtype.ext
    simpa using hc
  rw [hv, tau.commutes]
  simpa using hc.symm

end Helpers

section Construction
universe u
variable {T : Type u} [Group T] [Finite T]
  (psi : MulAut T) (chi : Irr T) (U : Irr (Ambient psi))
  (hU : ∀ g : T, U (SemidirectProduct.inl g) = chi g)
  (hRat : ∀ x, ∃ c : ℚ, U x = (c : ℂ))
  (geo : MatchedPairGeometry (normal psi) (outer psi))
  (hc : Subgroup.centralizer (normal psi : Set (Ambient psi)) = ⊥)
  (hBA : BrauerRealisationInput (Ambient psi))
  (hBH : BrauerRealisationInput (outer psi))

def pairOfFixed
    (hFixed : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      Irr.galoisConjugate hBA tau U = U) : CyclotomicMatchedPairData (normal psi) (outer psi)
    (chi.realization.pullbackOfEquiv (normalEquiv psi).symm)
    (conjugationImage (normal psi)) := by
  let Y := Irr.ofOrdinary (trivialCharacter (G := outer psi))
  let upper := (hBA.realise U.realization).representation
  let lower := (hBH.realise Y.realization).representation
  refine cyclotomicMatchedPairOfRepresentations (normal psi) (outer psi)
    (chi.realization.pullbackOfEquiv (normalEquiv psi).symm)
    (trivialCharacter (G := (normal psi ⊓ outer psi : Subgroup (Ambient psi))))
    geo upper lower ?_ ?_ (1 : Subgroup.centralizer (normal psi : Set (Ambient psi)) →*
      cyclotomicClosureˣ) ?_ ?_ ?_
  · intro n
    change (upper.character (n : Ambient psi) : ℂ) =
      chi.realization.character ((normalEquiv psi).symm n)
    rw [chi.realization_character]
    have hn : (SemidirectProduct.inl ((normalEquiv psi).symm n) : Ambient psi) = n.val :=
      congrArg Subtype.val ((normalEquiv psi).apply_symm_apply n)
    exact ((hBA.realise U.realization).affords n.val).trans
      ((congrFun U.realization_character n.val).trans (by rw [← hn]; exact hU _))
  · intro m
    exact ((hBH.realise Y.realization).affords _).trans
      ((congrFun Y.realization_character _).trans (by
        change (trivialCharacter (G := outer psi)).character _ =
          (trivialCharacter (G := (normal psi ⊓ outer psi : Subgroup (Ambient psi)))).character m
        rw [trivialCharacter_value, trivialCharacter_value]))
  · intro d v
    have hd : d.val = 1 := Subgroup.mem_bot.mp (hc ▸ d.property)
    change upper d.val v = (1 : cyclotomicClosure) • v
    rw [hd, map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro d v
    have hd : d.val = 1 := Subgroup.mem_bot.mp (hc ▸ d.property)
    have hd' : (⟨d.val, geo.centralizer_le d.property⟩ : outer psi) = 1 := Subtype.ext hd
    change lower ⟨d.val, geo.centralizer_le d.property⟩ v = (1 : cyclotomicClosure) • v
    rw [hd', map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro tau _
    have hu := hFixed tau
    have hy := rational_galois_fixed Y (fun g => ⟨1, by
      simpa only [Y, Irr.coe_ofOrdinary, Rat.cast_one] using
        (trivialCharacter_value (G := outer psi) g)⟩) hBH tau
    obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
      (normal psi) (outer psi) U Y hBA hBH tau
      (1 : Ambient psi ⧸ normal psi →* ℂˣ)
      (by simpa using hu) (by simpa using hy)
    exact ⟨Q⟩

def pair : CyclotomicMatchedPairData (normal psi) (outer psi)
    (chi.realization.pullbackOfEquiv (normalEquiv psi).symm)
    (conjugationImage (normal psi)) :=
  pairOfFixed psi chi U hU geo hc hBA hBH (rational_galois_fixed U hRat hBA)

def realizationOfFixed
    (hFixed : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      Irr.galoisConjugate hBA tau U = U)
    (C : Subgroup (MulAut T))
    (hImage : (conjugationImage (normal psi)).map
      (MulAut.congr (normalEquiv psi).symm).toMonoidHom = C) :
    CyclotomicMatchedPairRealization T chi.realization C where
  ambient := Ambient psi
  normal := normal psi
  lower := outer psi
  normalEquiv := (normalEquiv psi).symm
  actionGroup := conjugationImage (normal psi)
  pair := pairOfFixed psi chi U hU geo hc hBA hBH hFixed
  action_image := hImage

def realization (C : Subgroup (MulAut T))
    (hImage : (conjugationImage (normal psi)).map
      (MulAut.congr (normalEquiv psi).symm).toMonoidHom = C) :
    CyclotomicMatchedPairRealization T chi.realization C where
  ambient := Ambient psi
  normal := normal psi
  lower := outer psi
  normalEquiv := (normalEquiv psi).symm
  actionGroup := conjugationImage (normal psi)
  pair := pair psi chi U hU hRat geo hc hBA hBH
  action_image := hImage

theorem realization_lower_field (C : Subgroup (MulAut T))
    (hImage : (conjugationImage (normal psi)).map
      (MulAut.congr (normalEquiv psi).symm).toMonoidHom = C) :
    (realization psi chi U hU hRat geo hc hBA hBH C hImage).pair.alpha.field = ⊥ :=
  trivialCharacter_field

end Construction

section Original
variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (R : PrimitiveRecognition sigma f hr D hq) (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

def equalUpper (a : Bool) : Irr (Ambient phi) :=
  Irr.ofOrdinary ((G2OriginalEqualScalarUpperR28.upperCharacter sigma f hr D hq A R a).realization.pullbackOfEquiv A.equivalence)

theorem equalUpper_inl (a : Bool) (g : S) :
    equalUpper sigma f hr D hq R A a (SemidirectProduct.inl g) = R.character (.inl (a, a)) g := by
  change (G2OriginalEqualScalarUpperR28.upperCharacter sigma f hr D hq A R a).realization.character
    (A.equivalence (SemidirectProduct.inl g)) = _
  rw [Irr.realization_character, A.normal_value]
  exact G2OriginalEqualScalarUpperR28.upperCharacter_inner sigma f hr D hq A R a g

theorem equalUpper_rational (a : Bool) (x : Ambient phi) :
    ∃ c : ℚ, equalUpper sigma f hr D hq R A a x = (c : ℂ) := by
  change ∃ c : ℚ, (G2OriginalEqualScalarUpperR28.upperCharacter sigma f hr D hq A R a).realization.character (A.equivalence x) = (c : ℂ)
  rw [Irr.realization_character]
  exact G2OriginalEqualScalarUpperR28.upperCharacter_rational sigma f hr D hq A R a _

include A in
theorem equal_inertia (a : Bool) : characterStabilizer (R.character (.inl (a, a))) = ⊤ := by
  apply top_unique
  intro x _ g
  exact G2OriginalEqualScalarUpperR28.equal_character_automorphism_fixed sigma f hr D hq A R a x g

def equal_realization (a : Bool) (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (outer phi)) :
    CyclotomicMatchedPairRealization S (R.character (.inl (a, a))).realization
      (characterStabilizer (R.character (.inl (a, a)))) :=
  realization phi (R.character (.inl (a, a))) (equalUpper sigma f hr D hq R A a)
    (equalUpper_inl sigma f hr D hq R A a) (equalUpper_rational sigma f hr D hq R A a)
    (equal_geometry sigma f hr A) (G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A)
    hBA hBH _ ((G2OriginalFaithfulAmbientR28.action_image sigma f hr A).trans
      (equal_inertia sigma f hr D hq R A a).symm)

theorem equal_lower_field (a : Bool) (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (outer phi)) :
    (equal_realization sigma f hr D hq R A a hBA hBH).pair.alpha.field = ⊥ :=
  trivialCharacter_field

def mixedUpper (a b : Bool) (hne : a ≠ b) : Irr (Ambient (phi ^ 2)) :=
  Irr.ofOrdinary ((G2OriginalMixedScalarUpperR28.upperCharacter sigma f hr D hq R A a b hne).realization.pullbackOfEquiv (G2OriginalMixedScalarUpperR28.inertiaEquiv sigma f hr D hq R A a b hne))

theorem mixedUpper_inl (a b : Bool) (hne : a ≠ b) (g : S) :
    mixedUpper sigma f hr D hq R A a b hne (SemidirectProduct.inl g) = R.character (.inl (a, b)) g := by
  change (G2OriginalMixedScalarUpperR28.upperCharacter sigma f hr D hq R A a b hne).realization.character (G2OriginalMixedScalarUpperR28.normalEmbedding sigma f hr D hq R A a b hne g) = _
  rw [Irr.realization_character]
  exact G2OriginalMixedScalarUpperR28.upperCharacter_normal sigma f hr D hq R A a b hne g

theorem mixedUpper_rational (a b : Bool) (hne : a ≠ b) (x : Ambient (phi ^ 2)) :
    ∃ c : ℚ, mixedUpper sigma f hr D hq R A a b hne x = (c : ℂ) := by
  change ∃ c : ℚ, (G2OriginalMixedScalarUpperR28.upperCharacter sigma f hr D hq R A a b hne).realization.character (G2OriginalMixedScalarUpperR28.inertiaEquiv sigma f hr D hq R A a b hne x) = (c : ℂ)
  rw [Irr.realization_character]
  exact G2OriginalMixedScalarUpperR28.upperCharacter_rational sigma f hr D hq R A a b hne _

def mixed_realization (a b : Bool) (hne : a ≠ b)
    (hBA : BrauerRealisationInput (Ambient (phi ^ 2)))
    (hBH : BrauerRealisationInput (outer (phi ^ 2))) :
    CyclotomicMatchedPairRealization S (R.character (.inl (a, b))).realization
      (characterStabilizer (R.character (.inl (a, b)))) :=
  realization (phi ^ 2) (R.character (.inl (a, b))) (mixedUpper sigma f hr D hq R A a b hne)
    (mixedUpper_inl sigma f hr D hq R A a b hne) (mixedUpper_rational sigma f hr D hq R A a b hne)
    (mixed_geometry sigma f hr A) (G2OriginalFieldAmbientR28.centralizer_eq_bot sigma f hr A)
    hBA hBH _ ((G2OriginalFieldAmbientR28.action_image sigma f hr A).trans
      (G2OriginalScalarInertiaR28.mixed_inertia_eq_field sigma f hr D hq R A a b hne).symm)

theorem mixed_lower_field (a b : Bool) (hne : a ≠ b)
    (hBA : BrauerRealisationInput (Ambient (phi ^ 2)))
    (hBH : BrauerRealisationInput (outer (phi ^ 2))) :
    (mixed_realization sigma f hr D hq R A a b hne hBA hBH).pair.alpha.field = ⊥ :=
  trivialCharacter_field

end Original
end Feit.G2OriginalScalarMatchedPairR28
