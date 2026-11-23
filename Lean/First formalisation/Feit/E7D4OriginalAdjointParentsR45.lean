import Feit.E7D4OriginalSelectedJordanR45
import Feit.E7OddConnectedInvolutionSeriesR39

/-! Original D4-toral Step 4: the adjoint parents defined over the prime field.
The parameter has no extra scalar factor. The selected rational inverter
therefore returns every odd power to the SAME parameter, giving individual
rationality and positive-field fixation of all labels. Actual component and
central formulas give the quotient twist; a moved label then has irreducible
literal restriction by the retained index-two theorem. No rational parent,
field fixation or irreducible restriction is an input. The precise adjoint
Jordan/selected-transporter and component interpretations remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalAdjointParentsR45
open E7D4OriginalSelectedJordanR45

variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (s r : D) (hs4 : s ^ 4 = 1) (hr : r * s ^ 3 * r⁻¹ = s) (hrF : F r = r)
  (S : Subgroup H) [S.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F s S)
  (weyl : ℕ → W)
  (hprojection : ∀ m i w,
    J.projection (J.conjugationLabel (s ^ (2 * m + 1)) (selectedInverter r m) i) w =
      J.projection i (weyl m * w * (weyl m)⁻¹))

include hcentral hs4 hr in
theorem selected_power_returns (m : ℕ) :
    selectedInverter r m * s ^ (2 * m + 1) * (selectedInverter r m)⁻¹ = s := by
  simpa only [map_one, one_mul, one_pow] using
    selected_power iota hcentral (1 : C) s r hs4 hr m

include hcentral hs4 hr hrF hprojection in
theorem power_label_character (m : ℕ) (i : I) :
    J.character (s ^ (2 * m + 1)) i = J.character s i := by
  have hg : F (selectedInverter r m) = selectedInverter r m := by
    by_cases he : Even m
    · simp only [selectedInverter, if_pos he, map_one]
    · simpa only [selectedInverter, if_neg he] using hrF
  have he := J.conjugation_character (s ^ (2 * m + 1)) (selectedInverter r m) hg i
  rw [selected_power_returns iota hcentral s r hs4 hr m,
    selected_label_fixed iota sigma F s S J m (selectedInverter r m) (weyl m)
      (hprojection m) i] at he
  exact he.symm

include hcentral hs4 hr hrF hprojection in
theorem original_coefficient_fixed (gamma : Gamma) (i : I) (h : H) :
    (gamma ((J.character s i).closureValue h) : ℂ) = J.character s i h := by
  rw [J.power_character, coefficient_label_fixed iota sigma F s S J gamma i,
    power_label_character iota sigma F hcentral s r hs4 hr hrF S J weyl hprojection]

include hcentral hs4 hr hrF hprojection in
theorem original_rational_parent (i : I) : (J.character s i).field = ⊥ := by
  have hf : characterField (J.character s i : H → ℂ) ≤ cyclotomicClosure := by
    apply characterField_le_iff.mpr
    intro h
    simpa only [Irr.closureValue_coe] using ((J.character s i).closureValue h).property
  apply le_antisymm _ bot_le
  apply CanonicalExtensionField.characterField_le_of_numberField_fixed
    (J.character s i : H → ℂ) ⊥ bot_le hf
  intro gamma h
  have he : characterInField (J.character s i : H → ℂ) hf h =
      (J.character s i).closureValue h := by
    apply Subtype.ext
    exact (Irr.closureValue_coe (J.character s i) h).symm
  rw [he]
  apply Subtype.ext
  simpa only [Irr.closureValue_coe] using
    original_coefficient_fixed iota sigma F hcentral s r hs4 hr hrF S J weyl
      hprojection gamma.val i h

variable (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (p : ℕ) (hp : Odd p)
  (hfieldCharacter : ∀ i h, J.character s i (fieldH h) =
    J.character (s ^ p) (fieldLabel i) h)
  (fieldWeyl : W)
  (hfieldProjection : ∀ i w, J.projection (fieldLabel i) w =
    J.projection i (fieldWeyl * w * fieldWeyl⁻¹))

include hcentral hs4 hr hrF hprojection hp hfieldCharacter hfieldProjection in
theorem original_field_parent (i : I) (h : H) :
    J.character s i (fieldH h) = J.character s i h := by
  have hi : fieldLabel i = i := by
    apply J.projection_injective
    funext w
    exact (hfieldProjection i w).trans (J.projection_class i w fieldWeyl)
  obtain ⟨m, hm⟩ := hp
  have hp' : p = 2 * m + 1 := by omega
  rw [hfieldCharacter, hi, hp',
    power_label_character iota sigma F hcentral s r hs4 hr hrF S J weyl hprojection]

variable (tau : I → I) (htau : Function.Involutive tau)
  (hJ : Function.Injective (J.character s))
  (epsilon : H ⧸ S →* ℂˣ) (hepsilon : epsilon ≠ 1)
  (hindex : Nat.card (H ⧸ S) = 2)
  (c : C) (hc : sigma c = c) (hline : J.quotientLine c hc = epsilon)
  (nw : D) (hnw : F nw = nw) (hswap : nw * s * nw⁻¹ = iota c * s)
  (hcomponent : ∀ i w,
    J.projection (J.conjugationLabel s nw i) w = J.projection (tau i) w)

include htau hc hline hnw hswap hcomponent in
theorem original_component_twist (i : I) :
    (J.character s i).twist (epsilon.comp (QuotientGroup.mk' S)) =
      J.character s (tau i) := by
  have he := J.conjugation_character s nw hnw (tau i)
  rw [hswap, component_label iota sigma F s S J nw tau hcomponent, htau] at he
  apply Irr.ext
  intro h
  rw [Irr.twist_apply]
  have hv := congrArg (fun chi : Irr H => chi h) he
  have hcent := J.central_character c hc i h
  rw [central_label_fixed iota sigma F s S J c hc i, hline] at hcent
  exact hcent.symm.trans hv

include hJ hepsilon hindex htau hc hline hnw hswap hcomponent in
theorem original_moved_restriction (i : I) (hmoved : tau i ≠ i) :
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = (J.character s i : H → ℂ) ∘ S.subtype := by
  have hne : J.character s i ≠ J.character s (tau i) := by
    intro he
    exact hmoved (hJ he).symm
  have hdisjoint : Disjoint ({J.character s i} : Set (Irr H)) {J.character s (tau i)} := by
    apply Set.disjoint_left.mpr
    intro chi hi hj
    exact hne ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj))
  apply E7OddConnectedInvolutionSeriesR39.actual_restriction S
    {J.character s i} {J.character s (tau i)} epsilon hindex hepsilon hdisjoint
  · intro chi hchi
    have he : chi = J.character s i := Set.mem_singleton_iff.mp hchi
    subst chi
    exact Set.mem_singleton_iff.mpr
      (original_component_twist iota sigma F s S J tau htau epsilon c hc hline
        nw hnw hswap hcomponent i)
  · exact Set.mem_singleton _

include hcentral hs4 hr hrF hprojection hp hfieldCharacter hfieldProjection
  hJ hepsilon hindex htau hc hline hnw hswap hcomponent in
/-- One actual adjoint parent supplies its literal irreducible restriction,
rationality and field fixation together; the selected upper label is retained. -/
theorem original_moved_parent (i : I) (hmoved : tau i ≠ i) :
    (J.character s i).field = ⊥ ∧
    (∀ h : H, J.character s i (fieldH h) = J.character s i h) ∧
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = (J.character s i : H → ℂ) ∘ S.subtype := by
  exact ⟨original_rational_parent iota sigma F hcentral s r hs4 hr hrF S J weyl hprojection i,
    original_field_parent iota sigma F hcentral s r hs4 hr hrF S J weyl hprojection
      fieldH fieldLabel p hp hfieldCharacter fieldWeyl hfieldProjection i,
    original_moved_restriction iota sigma F s S J tau htau hJ epsilon hepsilon hindex
      c hc hline nw hnw hswap hcomponent i hmoved⟩

end Feit.E7D4OriginalAdjointParentsR45
