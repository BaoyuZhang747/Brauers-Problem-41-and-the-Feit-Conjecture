import Feit.FiniteCyclicInnerAction
import Feit.QuotientCharacterCommonReturnR11

/-! The original ambient-group construction for the exceptional triple cover.
The lower irreducible character may be nonlinear. Its same central trace and
exact field containment are derived in the original caller, not cited matched
pair inputs. Existing scalar and coefficient-return kernels do all matrix work. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SameCentreInnerMatchedR35

variable {G : Type*} [Group G] [Finite G]

/-- The original centre embeds into the centre of its actual lower subgroup. -/
def centerIn (H : Subgroup G) (hZ : Subgroup.center G ≤ H)
    (z : Subgroup.center G) : Subgroup.center H :=
  ⟨⟨z, hZ z.property⟩, by
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp z.property h⟩

/-- Equality of the normalized central traces gives the same scalar character. -/
theorem central_of_trace (rho : OrdinaryIrreducibleCharacter G)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H)
    (psi : OrdinaryIrreducibleCharacter H)
    (hc : ∀ z : Subgroup.center G,
      psi.character ⟨z, hZ z.property⟩ = (psi.degree : ℂ) * (rho.centralCharacter z : ℂ))
    (z : Subgroup.center G) :
    psi.centralCharacter (centerIn H hZ z) = rho.centralCharacter z := by
  apply Units.ext
  rw [psi.centralCharacter_coe_eq_character_div_degree]
  change psi.character ⟨z, hZ z.property⟩ / (psi.degree : ℂ) = _
  rw [hc]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr psi.degree_pos.ne')

/-- The same upper and lower models give the full matched pair with actual
ambient G, actual lower H, and exactly the transported inner action. -/
def realization (rho : OrdinaryIrreducibleCharacter G)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H) (hproper : H < ⊤)
    (psi : OrdinaryIrreducibleCharacter H)
    (hc : ∀ z : Subgroup.center G,
      psi.character ⟨z, hZ z.property⟩ = (psi.degree : ℂ) * (rho.centralCharacter z : ℂ))
    (hfield : rho.field ≤ psi.field)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) :
    CyclotomicMatchedPairRealization G rho (innerAutomorphisms G) := by
  let X := Irr.ofOrdinary rho
  let Y := Irr.ofOrdinary psi
  let R := (hG.realise X.realization).representation
  let S := (hH.realise Y.realization).representation
  have hR (g : G) : (R.character g : ℂ) = rho.character g :=
    ((hG.realise X.realization).affords g).trans (congrFun X.realization_character g)
  have hS (h : H) : (S.character h : ℂ) = psi.character h :=
    ((hH.realise Y.realization).affords h).trans (congrFun Y.realization_character h)
  let alpha := psi.pullbackOfEquiv
    (MulEquiv.subgroupCongr (top_inf_eq H : (⊤ : Subgroup G) ⊓ H = H))
  have halpha : alpha.field = psi.field :=
    psi.pullback_field _ _
  let geo : MatchedPairGeometry (⊤ : Subgroup G) H := {
    normal := inferInstance
    centralizer_le := by simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hZ
    factor := fun g => ⟨⟨g, Subgroup.mem_top g⟩, 1, by simp⟩
    lower_proper := by simpa only [top_inf_eq] using hproper }
  let P := cyclotomicMatchedPairOfRepresentations (⊤ : Subgroup G) H
    (rho.pullbackOfEquiv Subgroup.topEquiv) alpha geo R S
    (fun g => hR g) (fun h => hS ⟨h, h.property.2⟩)
    (FiniteCyclicInnerAction.scalarCharacter rho)
    (FiniteCyclicInnerAction.upper_scalar rho R hR)
    (by
      intro d v
      let z := FiniteCyclicInnerAction.centralizerEquiv d
      let zH := centerIn H hZ z
      let dH : Subgroup.centralizer ((⊤ : Subgroup H) : Set H) :=
        ⟨zH, by simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using zH.property⟩
      have hs := FiniteCyclicInnerAction.upper_scalar psi S hS dH v
      have he : FiniteCyclicInnerAction.scalarCharacter psi dH =
          FiniteCyclicInnerAction.scalarCharacter rho d := by
        apply Units.ext
        apply Subtype.ext
        change (LinearCharacterGalois.closure psi.centralCharacter
          (FiniteCyclicInnerAction.centralizerEquiv dH) : ℂ) =
          (LinearCharacterGalois.closure rho.centralCharacter z : ℂ)
        rw [LinearCharacterGalois.closure_coe, LinearCharacterGalois.closure_coe]
        exact congrArg (fun c : ℂˣ => (c : ℂ)) (central_of_trace rho H hZ psi hc z)
      rw [he] at hs
      exact hs)
    (by
      intro sigma hfix
      rw [halpha] at hfix
      have hX : Irr.galoisConjugate hG sigma X = X :=
        (Irr.galoisConjugate_eq_self_iff hG sigma X).mpr
          (fun x hx => hfix x (hfield hx))
      have hY : Irr.galoisConjugate hH sigma Y = Y :=
        (Irr.galoisConjugate_eq_self_iff hH sigma Y).mpr hfix
      obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
        (⊤ : Subgroup G) H X Y hG hH sigma 1
        (by simpa only [MonoidHom.one_comp, Irr.twist_one] using hX)
        (by simpa only [MonoidHom.one_comp, Irr.twist_one] using hY)
      exact ⟨Q⟩)
  exact {
    ambient := G
    normal := ⊤
    lower := H
    normalEquiv := Subgroup.topEquiv
    actionGroup := conjugationImage (⊤ : Subgroup G)
    pair := P
    action_image := FiniteCyclicInnerAction.inner_image }

/-- The public lower is the prescribed H, without replacing it by a carrier. -/
theorem realization_lower (rho : OrdinaryIrreducibleCharacter G)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H) (hproper : H < ⊤)
    (psi : OrdinaryIrreducibleCharacter H)
    (hc : ∀ z : Subgroup.center G,
      psi.character ⟨z, hZ z.property⟩ = (psi.degree : ℂ) * (rho.centralCharacter z : ℂ))
    (hfield : rho.field ≤ psi.field)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) :
    (realization rho H hZ hproper psi hc hfield hG hH).lower = H := rfl

/-- The lower field is exactly the prescribed irreducible character field. -/
theorem realization_alpha_field (rho : OrdinaryIrreducibleCharacter G)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H) (hproper : H < ⊤)
    (psi : OrdinaryIrreducibleCharacter H)
    (hc : ∀ z : Subgroup.center G,
      psi.character ⟨z, hZ z.property⟩ = (psi.degree : ℂ) * (rho.centralCharacter z : ℂ))
    (hfield : rho.field ≤ psi.field)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) :
    (realization rho H hZ hproper psi hc hfield hG hH).pair.alpha.field = psi.field :=
  psi.pullback_field _ (MulEquiv.subgroupCongr (top_inf_eq H)).surjective

end Feit.SameCentreInnerMatchedR35
