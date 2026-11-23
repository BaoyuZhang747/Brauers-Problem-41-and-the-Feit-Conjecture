import Feit.E8RealOddOriginalAutGeometryR50
import Feit.ConjugationImageTransport
import Feit.MackeyConsequences

/-! Canonical coordinates on the GIVEN real-odd actor preimage. The normal
copy and the lower intersection are identified with the SAME S and M by
subgroup equivalences and injective conjugation. Their action squares and
the lower carrier word are derived; no lower-character invariance is input.
The actor may be nonsplit and its positive field element need not have order f. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalActorCoordinatesR50
open NormalizerCyclicQuotientR14 (carrier)
open CharacterExtensions (quotientPreimage le_quotientPreimage)

variable {S : Type*} [Group S] [Finite S]

abbrev actor (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S)) :=
  quotientPreimage (innerAutomorphisms S) E0

abbrev normal (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S)) :=
  (innerAutomorphisms S).subgroupOf (actor E0)

abbrev lower (M : Subgroup S) (phi : MulAut S)
    (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S)) :=
  (carrier (M.map (MulAut.conj : S →* MulAut S)) phi).subgroupOf (actor E0)

variable [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
  (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S))

def normalEquiv : normal E0 ≃* S :=
  (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage (innerAutomorphisms S) E0)).trans
    (MonoidHom.ofInjective
      (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1).symm

theorem normalEquiv_value (x : normal E0) :
    MulAut.conj (normalEquiv hnonabelian E0 x) = ((x : actor E0) : MulAut S) := by
  exact MonoidHom.apply_ofInjective_symm
    (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
    (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage (innerAutomorphisms S) E0) x)

theorem original_normal_action (a : actor E0) (x : normal E0) :
    normalEquiv hnonabelian E0 (conjugationAction (normal E0) a x) =
      (a : MulAut S) (normalEquiv hnonabelian E0 x) := by
  apply (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
  calc
    MulAut.conj (normalEquiv hnonabelian E0
        (conjugationAction (normal E0) a x)) =
        (a : MulAut S) * ((x : actor E0) : MulAut S) * (a : MulAut S)⁻¹ :=
      normalEquiv_value hnonabelian E0 _
    _ = (a : MulAut S) * MulAut.conj (normalEquiv hnonabelian E0 x) *
        (a : MulAut S)⁻¹ := by rw [normalEquiv_value]
    _ = MulAut.conj ((a : MulAut S) (normalEquiv hnonabelian E0 x)) :=
      (E8RealOddOriginalAutGeometryR50.original_conjugation_covariance _ _).symm

theorem original_action_image :
    (conjugationImage (normal E0)).map
      (MulAut.congr (normalEquiv hnonabelian E0)).toMonoidHom = actor E0 := by
  rw [conjugationImage_map_congr (normal E0) (normalEquiv hnonabelian E0)
    (actor E0).subtype (original_normal_action hnonabelian E0)]
  exact Subgroup.range_subtype _

include hnonabelian in
theorem original_centralizer :
    Subgroup.centralizer (normal E0 : Set (actor E0)) = ⊥ := by
  rw [matched_restriction_centralizer (innerAutomorphisms S) (actor E0)
    (le_quotientPreimage (innerAutomorphisms S) E0),
    (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.2]
  simp only [Subgroup.bot_subgroupOf]

variable (M : Subgroup S) (phi : MulAut S)
  (hstable : ∀ s, phi s ∈ M ↔ s ∈ M)
  (f : ℕ) (horder : orderOf (outerAutomorphismMap S phi) = f)
  (n : S) (hn : n ∈ M) (hpower : phi ^ f = MulAut.conj n)

/-- Only the retained literal intersection calculation is used here. -/
def lowerEquiv : (normal E0).subgroupOf (lower M phi E0) ≃* M :=
  (MackeyConsequences.intersectionEquiv (normal E0) (lower M phi E0)).trans
    ((MulEquiv.subgroupCongr
      (E8RealOddOriginalPrescribedActorR50.original_prescribed_intersection
        (innerAutomorphisms S) (M.map (MulAut.conj : S →* MulAut S)) phi E0
        (M.map_le_range (MulAut.conj : S →* MulAut S))
        (E8RealOddOriginalAutGeometryR50.original_lower_normalized M phi hstable)
        f horder (MulAut.conj n) ⟨n, hn, rfl⟩ hpower)).trans
      ((Subgroup.subgroupOfEquivOfLe
        ((M.map_le_range (MulAut.conj : S →* MulAut S)).trans
          (le_quotientPreimage (innerAutomorphisms S) E0))).trans
        (M.equivMapOfInjective (MulAut.conj : S →* MulAut S)
          (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1).symm))

theorem lowerEquiv_value (x : (normal E0).subgroupOf (lower M phi E0)) :
    MulAut.conj ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower x : M) : S) =
      (((x : lower M phi E0) : actor E0) : MulAut S) := by
  let e := M.equivMapOfInjective (MulAut.conj : S →* MulAut S)
    (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
  let y : M.map (MulAut.conj : S →* MulAut S) :=
    ⟨(((x : lower M phi E0) : actor E0) : MulAut S),
      (E8RealOddOriginalAutGeometryR50.original_inner_intersection M phi hstable
        f horder n hn hpower).le ⟨x.property, (x : lower M phi E0).property⟩⟩
  change MulAut.conj ((e.symm y : M) : S) = y.val
  exact congrArg Subtype.val (e.apply_symm_apply y)

theorem original_lower_normal_square
    (x : (normal E0).subgroupOf (lower M phi E0)) :
    normalEquiv hnonabelian E0
      ⟨((x : lower M phi E0) : actor E0), x.property⟩ =
        ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower x : M) : S) := by
  apply (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
  rw [normalEquiv_value, lowerEquiv_value]

theorem original_lower_action (a : lower M phi E0)
    (x : (normal E0).subgroupOf (lower M phi E0)) :
    ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower
      (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x) : M) : S) =
        ((a : actor E0) : MulAut S)
          ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower x : M) : S) := by
  apply (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
  calc
    MulAut.conj ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower
        (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x) : M) : S) =
        ((a : actor E0) : MulAut S) *
          (((x : lower M phi E0) : actor E0) : MulAut S) *
          ((a : actor E0) : MulAut S)⁻¹ :=
      lowerEquiv_value hnonabelian E0 M phi hstable f horder n hn hpower _
    _ = ((a : actor E0) : MulAut S) *
        MulAut.conj ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower x : M) : S) *
        ((a : actor E0) : MulAut S)⁻¹ := by rw [lowerEquiv_value]
    _ = _ := (E8RealOddOriginalAutGeometryR50.original_conjugation_covariance _ _).symm

include hstable in
theorem original_lower_word (a : lower M phi E0) :
    ∃ m : M, ∃ z : ℤ,
      ((a : actor E0) : MulAut S) = MulAut.conj (m : S) * phi ^ z ∧
      (outerAutomorphismMap S phi) ^ z ∈ E0 := by
  obtain ⟨l, z, hz⟩ := NormalizerCyclicQuotientR14.exists_zpow
    (M.map (MulAut.conj : S →* MulAut S)) phi
    (E8RealOddOriginalAutGeometryR50.original_lower_normalized M phi hstable)
    ⟨((a : actor E0) : MulAut S), a.property⟩
  obtain ⟨m, hm, he⟩ := l.property
  refine ⟨⟨m, hm⟩, z, ?_, ?_⟩
  · exact hz.symm.trans (congrArg (fun t : MulAut S => t * phi ^ z) he.symm)
  · have ha := (a : actor E0).property
    change outerAutomorphismMap S ((a : actor E0) : MulAut S) ∈ E0 at ha
    rw [← hz, ← he, map_mul, map_zpow] at ha
    have hi : outerAutomorphismMap S (MulAut.conj m) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
    simpa only [hi, one_mul] using ha

theorem original_lower_action_word (a : lower M phi E0) :
    ∃ m : M, ∃ z : ℤ, (outerAutomorphismMap S phi) ^ z ∈ E0 ∧
      ∀ x : (normal E0).subgroupOf (lower M phi E0),
        ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower
          (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x) : M) : S) =
            (m : S) * (phi ^ z)
              ((lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower x : M) : S) *
              (m : S)⁻¹ := by
  obtain ⟨m, z, hw, hz⟩ := original_lower_word E0 M phi hstable a
  refine ⟨m, z, hz, ?_⟩
  intro x
  rw [original_lower_action, hw, MulAut.mul_apply, MulAut.conj_apply]

set_option pp.maxSteps 20000 in
#check normalEquiv
set_option pp.maxSteps 20000 in
#check normalEquiv_value
set_option pp.maxSteps 20000 in
#check original_normal_action
set_option pp.maxSteps 20000 in
#check original_action_image
set_option pp.maxSteps 20000 in
#check original_centralizer
set_option pp.maxSteps 20000 in
#check lowerEquiv
set_option pp.maxSteps 20000 in
#check lowerEquiv_value
set_option pp.maxSteps 20000 in
#check original_lower_normal_square
set_option pp.maxSteps 20000 in
#check original_lower_action
set_option pp.maxSteps 20000 in
#check original_lower_word
set_option pp.maxSteps 20000 in
#check original_lower_action_word
end Feit.E8RealOddOriginalActorCoordinatesR50
