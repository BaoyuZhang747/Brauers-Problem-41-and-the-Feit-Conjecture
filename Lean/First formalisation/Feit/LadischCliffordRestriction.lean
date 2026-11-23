import Feit.MackeyConstituentRestriction
import Feit.LadischConstituents

/-!
# The actual Clifford/Mackey constituent step in the replacement

From the published inertia correspondence and the actual Ladisch data we
construct ξ and τ₁, with ξ induced to Ξ and τ₁ induced to τ. The proved Mackey
constituent calculation gives ξ restricted to L ∩ V equal to the original
arbitrary multiple v τ₁. The nonzero ν intertwiners are part of the constructed
output, never extra assumptions on an unconstructed correspondent.
-/

noncomputable section
namespace Feit.LadischReplacement.Data

open Feit.NormalInductionCriterion

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η) (L : Subgroup A)

attribute [local instance] normal_V

/-- The literal intersection identification, with unchanged ambient values. -/
def cliffordIntersectionEquiv : D.V.subgroupOf L ≃* (L ⊓ D.V : Subgroup A) where
  toFun k := ⟨((k : L) : A), (k : L).property, k.property⟩
  invFun k := ⟨⟨(k : A), k.property.1⟩, k.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem cliffordIntersectionEquiv_coe (k : D.V.subgroupOf L) :
    (D.cliffordIntersectionEquiv L k : A) = ((k : L) : A) := rfl

theorem C_le_cliffordIntersection (hZL : Z ≤ L) : D.C ≤ L ⊓ D.V :=
  fun _ hc => ⟨hZL (D.C_le_Z hc), D.C_le_V hc⟩

/-- Concrete output of the constituent step. All displayed restriction and
induction equalities are proved by the constructor below. -/
structure CliffordRestrictionResult (hZL : Z ≤ L)
    (Ξ : OrdinaryIrreducibleCharacter A) (τ : OrdinaryIrreducibleCharacter L) (v : ℕ) where
  xi : OrdinaryIrreducibleCharacter D.V
  tauOne : OrdinaryIrreducibleCharacter (L ⊓ D.V : Subgroup A)
  xi_above : ∃ f : Representation.IntertwiningMap D.nu.representation
    (xi.representation.comp (Subgroup.inclusion D.C_le_V)), f ≠ 0
  xi_induced : Ξ.character = inducedCharacterFunction D.V xi.character
  tauOne_above : ∃ f : Representation.IntertwiningMap D.nu.representation
    (tauOne.representation.comp (Subgroup.inclusion (D.C_le_cliffordIntersection L hZL))), f ≠ 0
  tauOne_induced : τ.character = inducedCharacterFunction (D.V.subgroupOf L)
    (fun k => tauOne.character (D.cliffordIntersectionEquiv L k))
  homogeneous : ∀ k : (L ⊓ D.V : Subgroup A),
    xi.character (Subgroup.inclusion (show L ⊓ D.V ≤ D.V from inf_le_right) k) =
      (v : ℂ) * tauOne.character k

/-- Positivity follows from the actual homogeneous restriction, without
restricting its value to one. -/
theorem CliffordRestrictionResult.multiplicity_pos
    {hZL : Z ≤ L} {Ξ : OrdinaryIrreducibleCharacter A}
    {τ : OrdinaryIrreducibleCharacter L} {v : ℕ}
    (R : D.CliffordRestrictionResult L hZL Ξ τ v) : 0 < v := by
  apply Nat.pos_of_ne_zero
  intro hv
  have h := R.homogeneous 1
  simp only [map_one, OrdinaryIrreducibleCharacter.character_one, hv,
    Nat.cast_zero, zero_mul] at h
  exact R.xi.degree_pos.ne' (Nat.cast_eq_zero.mp h)

variable [L.Normal]

/-- The full source-shaped R06 step. It consumes the published Clifford
input, the prescribed η constituent and the already obtained homogeneous
restriction of Ξ. It constructs both correspondents and preserves v exactly. -/
theorem exists_cliffordRestriction
    (hZL : Z ≤ L)
    (hClifford : Feit.CliffordInertia.CliffordInertiaCorrespondenceInput (G := A))
    (Ξ : OrdinaryIrreducibleCharacter A) (τ : OrdinaryIrreducibleCharacter L) (v : ℕ)
    (hΞ : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ))
    (hres : ∀ l : L, Ξ.character (l : A) = (v : ℂ) * τ.character l) :
    Nonempty (D.CliffordRestrictionResult L hZL Ξ τ v) := by
  let : Fintype A := Fintype.ofFinite A
  have hνΞ := (D.liesAbove_nu_iff_eta_in_ambient (Irr.ofOrdinary Ξ)).mpr hΞ
  have hνHom : ∃ f : Representation.IntertwiningMap D.nu.representation
      (Ξ.representation.comp D.C.subtype), f ≠ 0 :=
    (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations D.C.subtype
      (Irr.ofOrdinary D.nu) (Irr.ofOrdinary Ξ)
      D.nu.representation Ξ.representation rfl rfl).mp hνΞ
  obtain ⟨ξ, hξ, hindΞ, _⟩ :=
    CliffordSubgroupCorrespondence.exists_correspondent D.C D.V D.C_le_V D.nu
      hClifford D.mem_V_iff Ξ hνHom
  have hcover : ∀ a : A, ∃ x : D.V, ∃ l : L, a = (x : A) * (l : A) := by
    intro a
    have hsup : D.V ⊔ L = ⊤ := by
      apply top_unique
      rw [← D.V_sup_Z]
      exact sup_le_sup_left hZL _
    have ha : a ∈ D.V ⊔ L := by rw [hsup]; trivial
    obtain ⟨x, hx, l, hl, he⟩ := Subgroup.mem_sup_of_normal_right.mp ha
    exact ⟨⟨x, hx⟩, ⟨l, hl⟩, he.symm⟩
  obtain ⟨τk, hτk, hindτ, hhom⟩ :=
    MackeyConstituentRestriction.exists_homogeneous_correspondent D.V L D.C
      D.C_le_V (D.C_le_Z.trans hZL) D.central_C D.nu
      (fun a ha => (D.mem_V_iff a).mpr ha) hcover Ξ ξ τ v hindΞ hres D.nu_linear hξ
  let e := D.cliffordIntersectionEquiv L
  let τ₁ := τk.pullbackOfEquiv e.symm
  have hτ₁ : ∃ f : Representation.IntertwiningMap D.nu.representation
      (τ₁.representation.comp (Subgroup.inclusion (D.C_le_cliffordIntersection L hZL))),
      f ≠ 0 := by
    obtain ⟨f, hf⟩ := hτk
    let b : Representation.IntertwiningMap D.nu.representation
        (τ₁.representation.comp (Subgroup.inclusion (D.C_le_cliffordIntersection L hZL))) :=
      { toLinearMap := f.toLinearMap
        isIntertwining' c :=
          f.isIntertwining' ((Subgroup.subgroupOfEquivOfLe (D.C_le_Z.trans hZL)).symm c) }
    refine ⟨b, ?_⟩
    intro hb
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun t : Representation.IntertwiningMap D.nu.representation
      (τ₁.representation.comp (Subgroup.inclusion (D.C_le_cliffordIntersection L hZL))) => t x) hb
  refine ⟨⟨ξ, τ₁, hξ, hindΞ, hτ₁, ?_, ?_⟩⟩
  · calc
      τ.character = inducedCharacterFunction (D.V.subgroupOf L) τk.character := hindτ
      _ = _ := rfl
  · intro k
    exact hhom (e.symm k)

end Feit.LadischReplacement.Data
