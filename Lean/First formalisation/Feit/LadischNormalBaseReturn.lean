import Feit.PrimitiveOriginalReturn
import Feit.LadischChiefGeometry

/-!+# The normal-base return for literal Ladisch replacement data

The published subgroup C is identified with V intersection Z by its actual
equality in the replacement record. Its constituent, inertia, centrality,
and the original eta induction formula are transported explicitly. The
derived chief subgroup supplies the centralizer hypothesis. Thus the final
return consumes the actual correspondent and matched pair without asking
again for these already determined normal-base hypotheses.
-/

noncomputable section
namespace Feit.LadischReplacement.Data

open NormalInductionCriterion

variable {G K : Type} [Group G] [Finite G] [Group K] [Finite K]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup K} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η)

attribute [local instance] normal_V

/-- The literal central subgroup identification, preserving ambient values. -/
def normalBaseIntersectionEquiv : (D.V ⊓ Z : Subgroup K) ≃* D.C where
  toFun x := ⟨(x : K), D.V_inf_Z ▸ x.property⟩
  invFun x := ⟨(x : K), D.V_inf_Z.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def normalBaseNu : OrdinaryIrreducibleCharacter (D.V ⊓ Z : Subgroup K) :=
  D.nu.pullbackOfEquiv D.normalBaseIntersectionEquiv

theorem normalBaseNu_central (k : (D.V ⊓ Z : Subgroup K)) :
    Subgroup.inclusion inf_le_left k ∈ Subgroup.center D.V :=
  D.central_C (D.normalBaseIntersectionEquiv k)

theorem normalBaseNu_inertia (x : K)
    (h : ∀ k : (D.V ⊓ Z : Subgroup K),
      D.normalBaseNu.character (normalConjugation (D.V ⊓ Z) x k) =
        D.normalBaseNu.character k) : x ∈ D.V := by
  apply (D.mem_V_iff x).mpr
  intro k
  have ht := h (D.normalBaseIntersectionEquiv.symm k)
  change D.nu.character (D.normalBaseIntersectionEquiv
    (normalConjugation (D.V ⊓ Z) x (D.normalBaseIntersectionEquiv.symm k))) =
      D.nu.character (D.normalBaseIntersectionEquiv (D.normalBaseIntersectionEquiv.symm k)) at ht
  have he : D.normalBaseIntersectionEquiv
      (normalConjugation (D.V ⊓ Z) x (D.normalBaseIntersectionEquiv.symm k)) =
        normalConjugation D.C x k := Subtype.ext rfl
  simpa only [he, MulEquiv.apply_symm_apply] using ht

theorem normalBaseNu_above (ξ : OrdinaryIrreducibleCharacter D.V)
    (h : ∃ f : Representation.IntertwiningMap D.nu.representation
      (ξ.representation.comp (Subgroup.inclusion D.C_le_V)), f ≠ 0) :
    ∃ f : Representation.IntertwiningMap D.normalBaseNu.representation
      (ξ.representation.comp (Subgroup.inclusion (show D.V ⊓ Z ≤ D.V from inf_le_left))),
      f ≠ 0 := by
  obtain ⟨f, hf⟩ := h
  let b : Representation.IntertwiningMap D.normalBaseNu.representation
      (ξ.representation.comp (Subgroup.inclusion (show D.V ⊓ Z ≤ D.V from inf_le_left))) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' k := f.isIntertwining' (D.normalBaseIntersectionEquiv k) }
  refine ⟨b, ?_⟩
  intro hb
  have hl := congrArg Representation.IntertwiningMap.toLinearMap hb
  apply hf
  apply Representation.IntertwiningMap.ext
  exact hl

/-- The prescribed eta is exactly the induction of the transported nu. -/
theorem normalBaseNu_induced :
    η.character = inducedCharacterFunction (D.V.subgroupOf Z)
      (fun k => D.normalBaseNu.character (MackeyConsequences.intersectionEquiv D.V Z k)) := by
  have hm : ∀ z : Z, (MulEquiv.refl Z) z ∈ D.C.subgroupOf Z ↔ z ∈ D.V.subgroupOf Z := by
    intro z
    change (z : K) ∈ D.C ↔ (z : K) ∈ D.V
    constructor
    · exact fun hz => D.C_le_V hz
    · intro hv
      rw [← D.V_inf_Z]
      exact ⟨hv, z.property⟩
  funext z
  rw [D.eta_induced]
  exact (InductionTransport.induced (MulEquiv.refl Z) (D.V.subgroupOf Z)
    (D.C.subgroupOf Z) hm
    (fun k => D.nu.character (Subgroup.subgroupOfEquivOfLe D.C_le_Z k)) z).symm

variable (L : Subgroup K) [L.Normal]

/-- The normal subgroup in V is the actual derived chief subgroup. -/
abbrev normalBaseChief : Subgroup D.V := (D.chiefDerived L).subgroupOf D.V

theorem normalBaseChief_map : (D.normalBaseChief L).map D.V.subtype = D.chiefDerived L := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    have hxV : x ∈ D.V := (ReplacementChiefGeometry.derived_le D.V L hx).2
    exact ⟨⟨x, hxV⟩, hx, rfl⟩

theorem normalBaseChief_centralizes (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    Z ≤ Subgroup.centralizer ((D.normalBaseChief L).map D.V.subtype : Set K) := by
  rw [D.normalBaseChief_map]
  exact D.Z_centralizes_chiefDerived L hZL

variable {Ω : Type} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H theta A)
  (e : D.normalBaseChief L ≃* N) (c : D.V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

include P hc in
/-- The replacement component branch returns to a proper subgroup of the
original group. All central-intersection, inertia, supplement, and eta
conditions are discharged from the literal replacement data. -/
theorem component_original_return
    (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hBrauer : BrauerRealisationInput D.V)
    (ξ : OrdinaryIrreducibleCharacter D.V) (v : ℕ)
    (homogeneous : ∀ n : D.normalBaseChief L,
      ξ.character (n : D.V) = (v : ℂ) * theta.character (e n))
    (hAbove : ∃ f : Representation.IntertwiningMap D.nu.representation
      (ξ.representation.comp (Subgroup.inclusion D.C_le_V)), f ≠ 0)
    (Ξ : OrdinaryIrreducibleCharacter K)
    (hΞ : Ξ.character = inducedCharacterFunction D.V ξ.character)
    (χ : OrdinaryIrreducibleCharacter G) (hχΞ : χ.field = Ξ.field) :
    0 < v ∧ ∃ J : Subgroup G, J < ⊤ ∧ J.index = (N ⊓ H).relIndex N ∧
      ∃ ψ : OrdinaryIrreducibleCharacter J, χ.field ≤ ψ.field := by
  let : Fintype K := Fintype.ofFinite K
  exact PrimitiveOriginalReturn.field_descent D.V Z D P e c hc
    (D.normalBaseChief_centralizes L hZL) D.V_sup_Z hBrauer ξ v homogeneous
    D.normalBaseNu D.normalBaseNu_central (D.normalBaseNu_above ξ hAbove)
    D.normalBaseNu_inertia Ξ hΞ D.normalBaseNu_induced χ hχΞ

end Feit.LadischReplacement.Data
