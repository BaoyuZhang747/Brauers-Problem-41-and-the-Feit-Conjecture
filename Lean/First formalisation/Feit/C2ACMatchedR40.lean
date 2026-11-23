import Feit.FiniteCyclicFixedFields
import Feit.CyclicAutomorphismCharacters
import Feit.OuterSemidirectCentralizerR38

/-! The AC upper model is joined to the SAME first-eight lower line.
The central character comparison and field model are intermediate outputs
of the AC/HC construction, not new published background assumptions. -/
noncomputable section
namespace Feit.C2ACMatchedR40
open CyclicAutomorphismAmbient

variable {N : Type} [Group N] [Finite N]
    (gamma : MulAut N) (rho0 psi : OrdinaryIrreducibleCharacter N)
local notation "E" => Ambient gamma
local notation "T" => normal gamma
local notation "psiN" => OrdinaryIrreducibleCharacter.pullbackOfEquiv psi (MulEquiv.symm (normalEquiv gamma))

/-- A literal AC field model and the retained lower line determine the same pair. -/
theorem exists_same_pair
    (H : Subgroup E) (Y : H →* ℂˣ)
    (alpha : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (geo : MatchedPairGeometry T H)
    (hY : ∀ m : (T ⊓ H : Subgroup E),
      alpha.character m = (Y ⟨m.val, m.property.2⟩ : ℂ))
    (hYfield : characterField (fun h => (Y h : ℂ)) ≤ alpha.field)
    (hYcentral : ∀ z : Subgroup.center N, ∃ h : H,
      (h : E) = SemidirectProduct.inl (z : N) ∧ Y h = rho0.centralCharacter z)
    (hcentral : ∀ z : Subgroup.center N,
      psi.centralCharacter z = rho0.centralCharacter z)
    (houter : ∀ q : Subgroup.zpowers gamma,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    {d : ℕ} (V : Representation alpha.field E (Fin d → alpha.field))
    (hV : Representation.IsIrreducible (coordinateScalarExtension alpha.field.subtype V))
    (hVnormal : ∀ n : N,
      (coordinateScalarExtension alpha.field.subtype V).character
        (SemidirectProduct.inl n) = psi.character n)
    (hB : BrauerRealisationInput E) :
    ∃ P : CyclotomicMatchedPairData T H psiN (conjugationImage T),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ g : E, (P.upper.character g : ℂ) =
        (coordinateScalarExtension alpha.field.subtype V).character g) ∧
      (∀ n : N, (P.upper.character (SemidirectProduct.inl n) : ℂ) = psi.character n) ∧
      HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  let X : OrdinaryIrreducibleCharacter E :=
    OrdinaryIrreducibleCharacter.mk (G := E) d
      (coordinateScalarExtension (K := alpha.field) (L := ℂ)
        (G := E) (m := Fin d) alpha.field.subtype V) hV
  have hX (t : T) : X.character (t : E) = (psiN).character t := by
    have he : SemidirectProduct.inl ((normalEquiv gamma).symm t) = (t : E) :=
      congrArg Subtype.val ((normalEquiv gamma).apply_symm_apply t)
    rw [← he]
    exact hVnormal ((normalEquiv gamma).symm t)
  have hXfield : X.field ≤ alpha.field := by
    apply characterField_le_iff.mpr
    intro g
    change (coordinateScalarExtension alpha.field.subtype V).character g ∈ alpha.field
    rw [coordinateScalarExtension_character]
    exact (V.character g).property
  have hnormal : T = (SemidirectProduct.inl : N →* E).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hcenter : Subgroup.centralizer (T : Set E) =
      (Subgroup.center N).map (SemidirectProduct.inl : N →* E) := by
    rw [hnormal]
    exact OuterSemidirectCentralizerR38.centralizer_normal
      (Subgroup.zpowers gamma).subtype houter
  have hZT : Subgroup.centralizer (T : Set E) ≤ T := by
    rw [hcenter, hnormal]
    intro c hc
    obtain ⟨z, _, hz⟩ := hc
    exact ⟨z, hz⟩
  have hdegree : ((psiN).degree : ℂ) = (psi.degree : ℂ) := by
    have he : (psiN).character (normalEquiv gamma 1) = psi.character 1 := by
      change psi.character ((normalEquiv gamma).symm (normalEquiv gamma 1)) = _
      rw [MulEquiv.symm_apply_apply]
    simpa only [map_one, OrdinaryIrreducibleCharacter.character_one] using he
  let nu := FiniteCyclicCentralCharacter.line T hZT psiN
  have hline (c : Subgroup.centralizer (T : Set E)) :
      nu c = Y ⟨c.val, geo.centralizer_le c.property⟩ := by
    have hc : c.val ∈ (Subgroup.center N).map (SemidirectProduct.inl : N →* E) := by
      rw [← hcenter]
      exact c.property
    obtain ⟨z, hz, hzc⟩ := hc
    obtain ⟨h, hh, hYh⟩ := hYcentral ⟨z, hz⟩
    have hch : (⟨c.val, geo.centralizer_le c.property⟩ : H) = h :=
      Subtype.ext (hzc.symm.trans hh.symm)
    have he : (⟨c.val, hZT c.property⟩ : T) = normalEquiv gamma z :=
      Subtype.ext hzc.symm
    apply Units.ext
    change (FiniteCyclicCentralCharacter.line T hZT psiN c : ℂ) = _
    rw [FiniteCyclicCentralCharacter.line_coe, he, hdegree, hch, hYh,
      ← hcentral ⟨z, hz⟩]
    change psi.character ((normalEquiv gamma).symm (normalEquiv gamma z)) /
      (psi.degree : ℂ) = _
    rw [MulEquiv.symm_apply_apply]
    exact (psi.centralCharacter_coe_eq_character_div_degree ⟨z, hz⟩).symm
  let R := (hB.realise X).representation
  let XX : CharacterExtensions T (Irr.ofOrdinary psiN) := ⟨Irr.ofOrdinary X, hX⟩
  have hR (g : E) : (R.character g : ℂ) = XX g := (hB.realise X).affords g
  have hRnormal (t : T) : (R.character (t : E) : ℂ) = (psiN).character t :=
    (hR (t : E)).trans (hX t)
  let mu := LinearCharacterGalois.closure nu
  have hscalar (c : Subgroup.centralizer (T : Set E)) (v : Fin 1 → cyclotomicClosure) :
      CyclotomicLinearCharacter.representation Y
        ⟨c, geo.centralizer_le c.property⟩ v = (mu c : cyclotomicClosure) • v := by
    rw [CyclotomicLinearCharacter.representation_apply]
    congr 1
    apply Subtype.ext
    rw [LinearCharacterGalois.closure_coe, LinearCharacterGalois.closure_coe]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) (hline c).symm
  let P := cyclotomicMatchedPairOfRepresentations T H psiN alpha geo R
    (CyclotomicLinearCharacter.representation Y) hRnormal
    (fun m => (CyclotomicLinearCharacter.character_coe Y _).trans (hY m).symm) mu
    (FiniteCyclicCentralCharacter.scalar T hZT psiN R hRnormal) hscalar
    (by
      intro sigma hsigma
      obtain ⟨ret, _⟩ := CyclotomicFixedReturns.commonReturn T (Irr.ofOrdinary psiN)
        XX R hR H Y alpha.field hXfield hYfield sigma hsigma
      exact ⟨ret⟩)
  exact ⟨P, rfl, rfl, (hB.realise X).affords,
    fun n => ((hB.realise X).affords _).trans (hVnormal n), HEq.rfl⟩

end Feit.C2ACMatchedR40
