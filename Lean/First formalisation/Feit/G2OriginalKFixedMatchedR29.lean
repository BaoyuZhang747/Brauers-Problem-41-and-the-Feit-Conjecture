import Feit.G2OriginalOddMatchedPairR28

/-! The original C3 times E lower group for a prescribed K-fixed upper
extension, K=Q(zeta3). Restriction and fixedness are ordinary derived-result
arguments of this bridge, not published inputs. The G2[1] caller constructs
them by odd duality and cyclic joining. No principal-series label is used. -/
noncomputable section
namespace Feit.G2OriginalKFixedMatchedR29
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient CyclicNormCarrier G2OriginalTrivialLowerR28
open G2OriginalLowerGeometryR28
open G2OriginalOddMatchedPairR28 (linearIrr linearIrr_value linear_galois_twist)

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
local notation "S" => fixed sigma (2 * f)
local notation "M" => lower sigma recognition f hf
local notation "h" => element sigma recognition f hf
local notation "H" => carrier M h

/-- The SAME original upper and fixed order-three lower characters are
realized once before every coefficient automorphism. -/
def realization (chi : Irr S) (U : Irr (Ambient phi))
    (hU : ∀ g : S, U (SemidirectProduct.inl g) = chi g)
    (hcard : Nat.card S = (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput H)
    (hfixed : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 3) tau →
        Irr.galoisConjugate hBA tau U = U) :
    CyclotomicMatchedPairRealization S chi.realization ⊤ := by
  let hline := (same_carrier_line sigma recognition f hf A.order).2.exists
  let Y : H →* ℂˣ := Classical.choose hline
  have hY : ∀ l : G2OriginalFixedThreeR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier M h) (lowerEquiv sigma recognition f hf l)) =
        G2OriginalFixedThreeR28.originalPsi sigma recognition l :=
    (Classical.choose_spec hline).1
  have hY1 : (Y (generator M h) : ℂ) = 1 := (Classical.choose_spec hline).2
  let R0 := (hBA.realise U.realization).representation
  let T0 := (hBH.realise (linearIrr Y).realization).representation
  let theta := chi.realization.pullbackOfEquiv (normalEquiv phi).symm
  let alpha := trivialAlpha sigma recognition f hf A
  let geo := trivial_geometry sigma recognition f hf A hcard
  have hR : ∀ n : normal phi, (R0.character (n : Ambient phi) : ℂ) = theta.character n := by
    intro n
    obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
    calc
      (R0.character (normalEquiv phi g : Ambient phi) : ℂ) =
          U.realization.character (normalEquiv phi g : Ambient phi) :=
        (hBA.realise U.realization).affords _
      _ = U (SemidirectProduct.inl g) := congrFun U.realization_character _
      _ = chi g := hU g
      _ = theta.character (normalEquiv phi g) := by
        change chi g = chi.realization.character ((normalEquiv phi).symm (normalEquiv phi g))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hT : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (T0.character ⟨(m : Ambient phi), m.property.2⟩ : ℂ) = alpha.character m := by
    intro m
    exact ((hBH.realise (linearIrr Y).realization).affords _).trans
      ((congrFun (linearIrr Y).realization_character _).trans
        ((linearIrr_value Y _).trans
          (trivial_lower_trace sigma recognition f hf A Y hY m)))
  have hc (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) : (d : Ambient phi) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f _ A]
    exact d.property
  let P : CyclotomicMatchedPairData (normal phi) H theta (conjugationImage (normal phi)) :=
    cyclotomicMatchedPairOfRepresentations (normal phi) H theta alpha geo R0 T0 hR hT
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
          simpa only [alpha, trivialAlpha_field] using hfix
        have hYfixed := same_line_fixed sigma recognition f hf A.order Y hY hY1 tau hfixK
        let ell : (Ambient phi) ⧸ normal phi →* ℂˣ := 1
        have hupper : Irr.galoisConjugate hBA tau U =
            U.twist (ell.comp (QuotientGroup.mk' (normal phi))) := by
          simpa only [ell, MonoidHom.one_comp, Irr.twist_one] using hfixed tau hfixK
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H U (linearIrr Y) hBA hBH tau ell hupper
          (linear_galois_twist Y
            (ell.comp ((QuotientGroup.mk' (normal phi)).comp (H).subtype)) hBH tau
            (by
              apply MonoidHom.ext
              intro x
              have hx := congrArg (fun Z : H →* ℂˣ => Z x) hYfixed
              simpa only [ell, MonoidHom.mul_apply, MonoidHom.comp_apply,
                MonoidHom.one_apply, one_mul] using hx))
        exact ⟨Q⟩)
  exact {
    ambient := Ambient phi
    normal := normal phi
    lower := H
    normalEquiv := (normalEquiv phi).symm
    actionGroup := conjugationImage (normal phi)
    pair := P
    action_image := G2OriginalFaithfulAmbientR28.action_image sigma f _ A
  }

theorem lower_field (chi : Irr S) (U : Irr (Ambient phi))
    (hU : ∀ g : S, U (SemidirectProduct.inl g) = chi g)
    (hcard : Nat.card S = (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput H)
    (hfixed : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 3) tau →
        Irr.galoisConjugate hBA tau U = U) :
    (realization sigma recognition f hf A chi U hU hcard hBA hBH hfixed).pair.alpha.field =
      cyclotomicField 3 :=
  trivialAlpha_field sigma recognition f hf A

#check realization
#check lower_field

end Feit.G2OriginalKFixedMatchedR29
