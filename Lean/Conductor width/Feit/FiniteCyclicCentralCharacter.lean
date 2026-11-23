import Feit.CentralizerScalar
import Feit.CentralCharacter
import Feit.CyclicNormCommonReturn

/-! Source central character on the full centralizer C_E(T) contained in T.
Its invariance and the scalar action on the original coefficient
representation follow from actual irreducibility and trace identities. -/

noncomputable section
namespace Feit.FiniteCyclicCentralCharacter

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)

def centerMap : Subgroup.centralizer (T : Set E) →* Subgroup.center T where
  toFun z := ⟨⟨z.val, hZT z.property⟩, by
    apply Subgroup.mem_center_iff.mpr
    intro t
    apply Subtype.ext
    exact z.property t.val t.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def line : Subgroup.centralizer (T : Set E) →* ℂˣ :=
  ρ.centralCharacter.comp (centerMap T hZT)

omit [Finite E] [T.Normal] in
theorem line_coe (z : Subgroup.centralizer (T : Set E)) :
    (line T hZT ρ z : ℂ) = ρ.character ⟨z.val, hZT z.property⟩ / (ρ.degree : ℂ) :=
  ρ.centralCharacter_coe_eq_character_div_degree (centerMap T hZT z)

omit [Finite E] [T.Normal] in
theorem line_field_le :
    characterField (fun z => (line T hZT ρ z : ℂ)) ≤ ρ.field := by
  apply characterField_le_iff.mpr
  intro z
  exact ρ.centralCharacter_mem_field (centerMap T hZT z)

variable {r : ℕ}
  (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
  (hR : ∀ t : T, (R.character (t : E) : ℂ) = ρ.character t)

include hR

omit [T.Normal] in
theorem normal_irreducible : Representation.IsIrreducible
    ((coordinateScalarExtension cyclotomicClosure.subtype R).comp T.subtype) := by
  let : Representation.IsIrreducible ρ.representation := ρ.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq ρ.representation
  funext t
  change ρ.character t =
    (coordinateScalarExtension cyclotomicClosure.subtype R).character (t : E)
  rw [coordinateScalarExtension_character]
  exact (hR t).symm

omit [Finite E] [T.Normal] in
theorem dimension_eq : r = ρ.degree := by
  have he := hR 1
  simpa using he

omit [T.Normal] in
theorem complex_scalar (z : Subgroup.centralizer (T : Set E)) :
    coordinateScalarExtension cyclotomicClosure.subtype R z.val =
      (line T hZT ρ z : ℂ) • (1 : Module.End ℂ (Fin r → ℂ)) := by
  let := normal_irreducible T ρ R hR
  have hz : CentralizerScalar.character T
      (coordinateScalarExtension cyclotomicClosure.subtype R) z = line T hZT ρ z := by
    apply Units.ext
    rw [← CentralizerScalar.normalized_trace, coordinateScalarExtension_character]
    change (R.character z.val : ℂ) / (Module.finrank ℂ (Fin r → ℂ) : ℂ) = _
    rw [hR ⟨z.val, hZT z.property⟩, line_coe]
    simp only [Module.finrank_pi, Fintype.card_fin,
      dimension_eq T ρ R hR]
  rw [CentralizerScalar.representation_eq_scalar T
    (coordinateScalarExtension cyclotomicClosure.subtype R) z, hz]

theorem scalar (z : Subgroup.centralizer (T : Set E)) (v : Fin r → cyclotomicClosure) :
    R z.val v = (LinearCharacterGalois.closure (line T hZT ρ) z : cyclotomicClosure) • v := by
  have hm := congrArg LinearMap.toMatrix' (complex_scalar T hZT ρ R hR z)
  rw [toMatrix_coordinateScalarExtension] at hm
  have he : R z.val = (LinearCharacterGalois.closure (line T hZT ρ) z : cyclotomicClosure) •
      (1 : Module.End cyclotomicClosure (Fin r → cyclotomicClosure)) := by
    apply LinearMap.toMatrix'.injective
    funext i j
    apply Subtype.ext
    have hentry := congrFun (congrFun hm i) j
    change ((LinearMap.toMatrix' (R z.val) i j : cyclotomicClosure) : ℂ) = _ at hentry
    by_cases hij : j = i <;>
      simpa [LinearCharacterGalois.closure_coe, Matrix.one_apply, Pi.single_apply, hij] using hentry
  rw [he]
  rfl

omit [Finite E] in
theorem line_invariant (g : E) (z : Subgroup.centralizer (T : Set E)) :
    line T hZT ρ (conjugationAction (Subgroup.centralizer (T : Set E)) g z) =
      line T hZT ρ z := by
  apply Units.ext
  rw [line_coe, line_coe, ← hR, ← hR]
  change (R.character (g * z.val * g⁻¹) : ℂ) / (ρ.degree : ℂ) = _
  rw [Representation.char_conj]

end Feit.FiniteCyclicCentralCharacter
