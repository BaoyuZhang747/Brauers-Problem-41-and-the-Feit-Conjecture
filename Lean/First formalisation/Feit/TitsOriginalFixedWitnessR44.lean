import Feit.TitsOriginalFixedSourceR44

/-! Retain the SAME ordinary extensions and fields required by exc:tits.
The rational/cubic branch reuses the exact retained m-specific constructor;
its coarse public disjunction cannot supply the cubic field inclusion.
The Gaussian branch reuses the actual centralizer construction unchanged.
No new line, local-group theorem, or independent matched witness is chosen. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

-- Exact public alias of the retained, kernel-checked private theorem.
run_cmd Lean.Elab.Command.liftTermElabM do
  let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.Feit.TitsFixedCyclicOriginalR37 0) "Feit")
    "TitsFixedCyclicOriginalR37") "exists_from_odd_value"
  let aliasName := `Feit.TitsOriginalFixedWitnessR44.retained_odd_value
  let .thmInfo original ← Lean.getConstInfo originalName
    | throwError "Expected the inventoried checked original theorem"
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Kernel checking must remain enabled"
  let value := Lean.mkConst originalName (original.levelParams.map Lean.Level.param)
  Lean.addDecl (.thmDecl { name := aliasName, levelParams := original.levelParams, type := original.type, value := value }) (forceExpose := true)
  let .thmInfo reused ← Lean.getConstInfo aliasName
    | throwError "Expected a theorem alias"
  unless reused.levelParams == original.levelParams && reused.type == original.type do
    throwError "The alias changed the exact original type or universe parameters"
  unless reused.value == value do
    throwError "The alias is not exactly the original checked theorem constant"

namespace Feit.TitsOriginalFixedWitnessR44
open TitsOriginalFixedSourceR44 FiniteCyclicCarrier

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
  (hnonabelian : ¬ IsMulCommutative G)

/-- Same H, Y and P, with both extension-field bounds retained. -/
def FixedWitness (rho : OrdinaryIrreducibleCharacter G)
    (X : OrdinaryIrreducibleCharacter (MulAut G)) : Prop :=
  ∃ (H : Subgroup (MulAut G)) (Y : H →* ℂˣ),
    ∃ P : CyclotomicMatchedPairData (innerAutomorphisms G) H
        (innerCharacter hnonabelian rho) (conjugationImage (innerAutomorphisms G)),
      P.lowerDimension = 1 ∧ X.field ≤ P.alpha.field ∧
      characterField (fun y => (Y y : ℂ)) = P.alpha.field ∧
      (∀ g, (P.upper.character g : ℂ) = X.character g) ∧
      (∀ y, (P.lower.character y : ℂ) = (Y y : ℂ))

/-- The same seven table extensions, preserving the selected branch's field. -/
theorem original_cyclic_witness
    (hindex : (innerAutomorphisms G).index = 2)
    (rho : OrdinaryIrreducibleCharacter G) (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (h4 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 4)
    (h12 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 12)
    (hfields : X.field = ⊥ ∨
      ∃ a : ℂ, a ^ 2 = -3 ∧ X.field = IntermediateField.adjoin ℚ {a})
    (hB : BrauerRealisationInput (MulAut G)) : FixedWitness hnonabelian rho X := by
  have hc := (TitsAutomorphismGeometryR37.center_and_inner_centralizer G hnonabelian).2.2
  rcases hfields with hrational | ⟨a, ha, hfield⟩
  · obtain ⟨h,hout,horder⟩ := h4
    have hf : X.field ≤ cyclotomicField 1 := by rw [hrational]; exact bot_le
    obtain ⟨Y,P,hp,hd,hy,hu,hl⟩ :=
      retained_odd_value
        (innerAutomorphisms G) hindex (inner_nonabelian hnonabelian) hc
        (innerCharacter hnonabelian rho) X (extension_on_inner hnonabelian rho X hX)
        h hout 1 (by decide) 1 IsPrimitiveRoot.one
        (by rw [horder]; decide) (by decide) hf hB
    exact ⟨carrier ⊥ h,Y,P,hd,hf.trans_eq hp.symm,hy.trans hp.symm,hu,hl⟩
  · obtain ⟨h,hout,horder⟩ := h12
    let c : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)
    have hc3 : IsPrimitiveRoot (c : ℂ) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hf : X.field ≤ cyclotomicField 3 := by
      rw [hfield]
      exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three a ha
    obtain ⟨Y,P,hp,hd,hy,hu,hl⟩ :=
      retained_odd_value
        (innerAutomorphisms G) hindex (inner_nonabelian hnonabelian) hc
        (innerCharacter hnonabelian rho) X (extension_on_inner hnonabelian rho X hX)
        h hout 3 (by decide) c hc3
        (by rw [horder]; decide) (by decide) hf hB
    exact ⟨carrier ⊥ h,Y,P,hd,hf.trans_eq hp.symm,hy.trans hp.symm,hu,hl⟩

/-- The same five Gaussian table extensions, on the original centralizer H. -/
theorem original_gaussian_witness
    (hindex : (innerAutomorphisms G).index = 2) (hGcard : Nat.card G = 17971200)
    (houter : ∀ g : MulAut G, g ∉ innerAutomorphisms G → orderOf g ≠ 2)
    (hclasses : ∀ u : innerAutomorphisms G, orderOf u = 2 →
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 10240 ∨
      Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 1536)
    (d : GaussianLocalSource G)
    (rho : OrdinaryIrreducibleCharacter G) (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (hfield : X.field = IntermediateField.adjoin ℚ {Complex.I})
    (hB : BrauerRealisationInput (MulAut G)) : FixedWitness hnonabelian rho X := by
  have hTcard : Nat.card (innerAutomorphisms G) = 17971200 :=
    (Nat.card_congr (innerEquiv hnonabelian).toEquiv).symm.trans hGcard
  have hc := (TitsAutomorphismGeometryR37.center_and_inner_centralizer G hnonabelian).2.2
  have hf : X.field ≤ cyclotomicField 4 := by
    rw [hfield, ← cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4) Complex.isPrimitiveRoot_I]
  obtain ⟨Y,P,hp,hd,hy,hu,hl⟩ := TitsFixedLocalOriginalR37.exists_same_local_pair
    (innerAutomorphisms G) d.H hindex hTcard houter hclasses d.z d.z_order
    d.centralizer d.H_card d.Q d.Q_core d.Q_card d.phi d.faithful d.N_card d.K_card
    d.quotient d.class_data (innerCharacter hnonabelian rho) X
    (extension_on_inner hnonabelian rho X hX) hc hfield hB
  exact ⟨d.H,Y,P,hd,hf.trans_eq hp.symm,hy.trans hp.symm,hu,hl⟩

/-- The retained lower trace is literally the restriction of the same Y. -/
theorem same_lower_restriction
    (rho : OrdinaryIrreducibleCharacter G) (H : Subgroup (MulAut G))
    (Y : H →* ℂˣ)
    (P : CyclotomicMatchedPairData (innerAutomorphisms G) H
      (innerCharacter hnonabelian rho) (conjugationImage (innerAutomorphisms G)))
    (hl : ∀ y, (P.lower.character y : ℂ) = (Y y : ℂ))
    (l : (innerAutomorphisms G ⊓ H : Subgroup (MulAut G))) :
    (Y ⟨l.val,l.property.2⟩ : ℂ) = P.alpha.character l :=
  (hl _).symm.trans (P.lower_affords l)

/-- Retain the ordinary witnesses alongside the SAME original full-inertia pair. -/
theorem original_fixed_witness_and_relation
    (hindex : (innerAutomorphisms G).index = 2)
    (rho : OrdinaryIrreducibleCharacter G) (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g, X.character (MulAut.conj g) = rho.character g)
    (a : MulAut G) (ha : a ∉ innerAutomorphisms G)
    (hw : FixedWitness hnonabelian rho X) :
    ∃ (H : Subgroup (MulAut G)) (Y : H →* ℂˣ),
      ∃ P : CyclotomicMatchedPairData (innerAutomorphisms G) H
          (innerCharacter hnonabelian rho) (conjugationImage (innerAutomorphisms G)),
        P.lowerDimension = 1 ∧ X.field ≤ P.alpha.field ∧
        characterField (fun y => (Y y : ℂ)) = P.alpha.field ∧
        (∀ g, (P.upper.character g : ℂ) = X.character g) ∧
        (∀ y, (P.lower.character y : ℂ) = (Y y : ℂ)) ∧
        ∃ D : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
          D.ambient = MulAut G ∧ HEq D.normal (innerAutomorphisms G) ∧ HEq D.lower H ∧
          HEq D.pair.upper P.upper ∧ HEq D.pair.lower P.lower ∧
          D.pair.alpha.field = P.alpha.field ∧ D.pair.lowerDimension = P.lowerDimension := by
  obtain ⟨H,Y,P,hd,hf,hy,hu,hl⟩ := hw
  refine ⟨H,Y,P,hd,hf,hy,hu,hl,?_⟩
  exact TitsOriginalActionRealizationR37.exists_same_original_realization hnonabelian rho
    hindex a ha (extension_invariant rho X hX a) H
    (innerCharacter hnonabelian rho) X hX P hu

end Feit.TitsOriginalFixedWitnessR44
