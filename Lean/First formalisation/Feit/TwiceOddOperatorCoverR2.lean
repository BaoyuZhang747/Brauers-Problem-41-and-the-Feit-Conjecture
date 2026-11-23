import Feit.FaithfulOperatorScalarsR2
import Feit.CentralDefectOuterPreimageR2
import Feit.CentralDefectCentralizerGeometryR2
import Feit.TwiceOddCentralSylowGeometryR2

/-! The source's full outer-preimage operator group, with its actual scalar
centralizer and odd scalar quotient. The ambient quotient by the normal
subgroup is not assumed to be a two-group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddOperatorCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

abbrev Ambient := CentralDefectOuterPreimageR2.E0 χ R hχ hfaithful B
abbrev normal := CentralDefectOuterPreimageR2.normal χ R hχ hfaithful B
abbrev normalEquiv := CentralDefectOuterPreimageR2.normalEquiv χ R hχ hfaithful B
abbrev centralizer := Subgroup.centralizer
  (normal χ R hχ hfaithful B : Set (Ambient χ R hχ hfaithful B))

theorem fullCentralizer_le_preimage :
    Subgroup.centralizer (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
      Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ)) ≤
        CentralDefectOuterPreimageR2.operatorPreimage χ R hχ hfaithful B := by
  intro c hc
  change FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful c ∈
    CentralDefectOuterPreimageR2.automorphisms B
  have he : FaithfulOperatorScalarsR2.scalarEmbedding χ R hχ
      (FaithfulOperatorScalarsR2.scalarRoots χ R hχ hfaithful ⟨c, hc⟩) = c :=
    FaithfulOperatorScalarsR2.scalarRoots_spec χ R hχ hfaithful ⟨c, hc⟩
  rw [← he,
    FaithfulOperatorScalarsR2.action_scalar]
  exact Subgroup.one_mem _

theorem centralizer_eq_subgroupOf : centralizer χ R hχ hfaithful B =
    (Subgroup.centralizer (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
      Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ))).subgroupOf
        (CentralDefectOuterPreimageR2.operatorPreimage χ R hχ hfaithful B) := by
  ext c
  constructor
  · intro hc x hx
    obtain ⟨t, rfl⟩ := hx
    have he := hc (CentralDefectOuterPreimageR2.embedding χ R hχ hfaithful B t)
      (normalEquiv χ R hχ hfaithful B t).property
    exact congrArg Subtype.val he
  · intro hc x hx
    apply Subtype.ext
    exact hc x.val hx

def centralizerEquiv : centralizer χ R hχ hfaithful B ≃*
    Subgroup.centralizer (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
      Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ)) :=
  (MulEquiv.subgroupCongr (centralizer_eq_subgroupOf χ R hχ hfaithful B)).trans
    (Subgroup.subgroupOfEquivOfLe (fullCentralizer_le_preimage χ R hχ hfaithful B))

def scalarEquiv : PerfectInvariantCoverR2.Coefficients V ≃* centralizer χ R hχ hfaithful B :=
  (FaithfulOperatorScalarsR2.scalarEquiv χ R hχ hfaithful).trans
    (centralizerEquiv χ R hχ hfaithful B).symm

theorem card_centralizer : Nat.card (centralizer χ R hχ hfaithful B) = Module.finrank ℂ V := by
  rw [Nat.card_congr (centralizerEquiv χ R hχ hfaithful B).toEquiv]
  exact FaithfulOperatorScalarsR2.card_centralizer χ R hχ hfaithful

theorem centralizer_le_center : centralizer χ R hχ hfaithful B ≤
    Subgroup.center (Ambient χ R hχ hfaithful B) := by
  intro c hc
  have hcfull : c.val ∈ Subgroup.centralizer
      (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
        Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ)) := by
    rw [centralizer_eq_subgroupOf] at hc
    exact hc
  have hz := FaithfulInvariantOperatorGroupR2.centralizer_le_center χ R hχ hfaithful hcfull
  apply Subgroup.mem_center_iff.mpr
  intro g
  exact Subtype.ext (Subgroup.mem_center_iff.mp hz g.val)

theorem card_normal_intersection (hZ : Nat.card (Subgroup.center T) = 2) :
    Nat.card ((normal χ R hχ hfaithful B).subgroupOf (centralizer χ R hχ hfaithful B)) = 2 := by
  rw [← Subgroup.inf_subgroupOf_right]
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show normal χ R hχ hfaithful B ⊓ centralizer χ R hχ hfaithful B ≤
      centralizer χ R hχ hfaithful B from inf_le_right)).toEquiv]
  rw [CentralDefectCentralizerGeometryR2.inf_centralizer_eq_map_center,
    Subgroup.card_map_of_injective (normal χ R hχ hfaithful B).subtype_injective]
  rw [← Nat.card_congr (Subgroup.centerCongr (normalEquiv χ R hχ hfaithful B)).toEquiv]
  exact hZ

theorem card_scalar_quotient (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) :
    Nat.card ((centralizer χ R hχ hfaithful B) ⧸
      (normal χ R hχ hfaithful B).subgroupOf (centralizer χ R hχ hfaithful B)) = s := by
  have he := (normal χ R hχ hfaithful B).subgroupOf
    (centralizer χ R hχ hfaithful B) |>.card_eq_card_quotient_mul_card_subgroup
  rw [card_centralizer, card_normal_intersection χ R hχ hfaithful B hZ, hd] at he
  change 2 * s = Nat.card ((centralizer χ R hχ hfaithful B) ⧸
    (normal χ R hχ hfaithful B).subgroupOf (centralizer χ R hχ hfaithful B)) * 2 at he
  omega

theorem scalar_quotient_odd (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    Odd (Nat.card ((centralizer χ R hχ hfaithful B) ⧸
      (normal χ R hχ hfaithful B).subgroupOf (centralizer χ R hχ hfaithful B))) := by
  rw [card_scalar_quotient χ R hχ hfaithful B hZ s hd]
  exact hs

theorem action_kernel : (CentralDefectOuterPreimageR2.action χ R hχ hfaithful B).ker =
    centralizer χ R hχ hfaithful B := by
  ext c
  change CentralDefectOuterPreimageR2.action χ R hχ hfaithful B c = 1 ↔ _
  constructor
  · intro hc x hx
    have ha : FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful c.val = 1 :=
      congrArg Subtype.val hc
    have hmem : c.val ∈ Subgroup.centralizer
        (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
          Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ)) := by
      have he : conjugationAction (FaithfulInvariantOperatorGroupR2.normal χ R hχ) c.val = 1 := by
        apply (MulAut.congr (FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful).symm).injective
        simpa only [FaithfulInvariantOperatorGroupR2.action, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, map_one] using ha
      exact (conjugationAction_ker _).le he
    apply Subtype.ext
    exact hmem x.val hx
  · intro hc
    apply Subtype.ext
    change FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful c.val = 1
    have hmem : c.val ∈ Subgroup.centralizer
        (FaithfulInvariantOperatorGroupR2.normal χ R hχ :
          Set (FaithfulInvariantOperatorGroupR2.Operators χ R hχ)) := by
      rw [centralizer_eq_subgroupOf] at hc
      exact hc
    rw [← FaithfulOperatorScalarsR2.scalarRoots_spec χ R hχ hfaithful ⟨c.val, hmem⟩,
      FaithfulOperatorScalarsR2.action_scalar]

def outerMap : Ambient χ R hχ hfaithful B →* B :=
  (CentralDefectOuterPreimageR2.outerProjection B).comp
    (CentralDefectOuterPreimageR2.action χ R hχ hfaithful B)

theorem outerMap_kernel : (outerMap χ R hχ hfaithful B).ker =
    normal χ R hχ hfaithful B ⊔ centralizer χ R hχ hfaithful B := by
  change (CentralDefectOuterPreimageR2.outerProjection B).ker.comap
    (CentralDefectOuterPreimageR2.action χ R hχ hfaithful B) = _
  rw [CentralDefectOuterPreimageR2.outerProjection_ker,
    ← CentralDefectOuterPreimageR2.normal_map_action χ R hχ hfaithful B,
    Subgroup.comap_map_eq, action_kernel]

theorem outerMap_surjective
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T)) :
    Function.Surjective (outerMap χ R hχ hfaithful B) :=
  (CentralDefectOuterPreimageR2.outerProjection_surjective B).comp
    (CentralDefectOuterPreimageR2.action_surjective χ R hχ hfaithful B hB)

instance centralizer_normal : (centralizer χ R hχ hfaithful B).Normal :=
  TwiceOddCentralSylowGeometryR2.central_normal _ (centralizer_le_center χ R hχ hfaithful B)

def outerQuotientEquiv
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T)) :
    Ambient χ R hχ hfaithful B ⧸
      (normal χ R hχ hfaithful B ⊔ centralizer χ R hχ hfaithful B) ≃* B :=
  QuotientGroup.liftEquiv _ (outerMap_surjective χ R hχ hfaithful B hB)
    (outerMap_kernel χ R hχ hfaithful B).symm

theorem outerQuotient_isTwoGroup
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) :
    IsPGroup 2 (Ambient χ R hχ hfaithful B ⧸
      (normal χ R hχ hfaithful B ⊔ centralizer χ R hχ hfaithful B)) :=
  hBtwo.of_equiv (outerQuotientEquiv χ R hχ hfaithful B hB).symm

end Feit.TwiceOddOperatorCoverR2
