import Feit.E7D4OriginalSelectedFieldR45

/-! Original fixed-component constituents give the actual diagonal pair.
The same Jordan family supplies the component count and the selected-power
Galois/field arguments. The two-constituent count, distinctness, literal
restriction and both pair invariances are all derived. Actual source/model
data remain explicit; no desired pair or rationality premise is supplied. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalFixedPairR45
open E7D4OriginalSelectedJordanR45 EndomorphismFixedPeriodR11

variable {K D U W I : Type*} {H N : Type}
  [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W] [Group N]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (t eps : Kˣ) (heps : eps ^ 2 = 1) (ht : sigma t = eps * t)
  (y r : D) (hy4 : y ^ 4 = 1) (hr : r * y ^ 3 * r⁻¹ = y) (hrF : F r = r)
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
  (weyl : ℕ → W)
  (hprojection : ∀ m i w,
    J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1)) (selectedInverter r m) i) w =
      J.projection i (weyl m * w * (weyl m)⁻¹))
  (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (p : ℕ) (hp : Odd p)
  (hfieldCharacter : ∀ i h, J.character (iota t * y) i (fieldH h) =
    J.character ((iota t * y) ^ p) (fieldLabel i) h)
  (fieldWeyl : W)
  (hfieldProjection : ∀ i w, J.projection (fieldLabel i) w =
    J.projection i (fieldWeyl * w * fieldWeyl⁻¹))
  (tau : I → I) (htau : Function.Involutive tau)
  (hJ : Function.Injective (J.character (iota t * y)))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : ∀ c : fixed sigma.toMonoidHom 1, J.quotientLine c.val c.property = lineEquiv c)
  (norm : D →* Kˣ) (hnorm : ∀ c, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : I,
    (J.character (iota t * y) i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character (iota t * y) j → ∃ g : D,
        g * (iota c.val * (iota t * y)) * g⁻¹ = iota t * y)
  (nw : D) (hnw : F nw = nw)
  (hswap : nw * (iota t * y) * nw⁻¹ = iota (-1) * (iota t * y))
  (hcomponent : ∀ i w,
    J.projection (J.conjugationLabel (iota t * y) nw i) w = J.projection (tau i) w)
  (hodd : (-1 : K) ≠ 1)

include hJ hminus hline hnorm hclass hnw hswap hcomponent htau hodd in
theorem fixed_constituents_card (label : I) (hfixed : tau label = label) :
    Nat.card {rho : Irr M // Irr.LiesAbove M.subtype rho (J.character (iota t * y) label)} = 2 := by
  classical
  have hconj : F nw = nw → ∀ i,
      J.character (nw * (iota t * y) * nw⁻¹) (tau i) = J.character (iota t * y) i := by
    intro hF i
    have h := J.conjugation_character (iota t * y) nw hF i
    rw [component_label iota sigma F (iota t * y) M J nw tau hcomponent i] at h
    exact h
  have hcent : ∀ i h, J.character (iota (-1) * (iota t * y)) i h =
      (lineEquiv (E7A7OriginalSelfTwistsR44.minus sigma hminus)
        (QuotientGroup.mk' M h) : ℂ) * J.character (iota t * y) i h := by
    intro i h
    have hv := J.central_character (-1) hminus i h
    rw [central_label_fixed iota sigma F (iota t * y) M J (-1) hminus i] at hv
    have hl := hline (E7A7OriginalSelfTwistsR44.minus sigma hminus)
    change J.quotientLine (-1) hminus = lineEquiv (E7A7OriginalSelfTwistsR44.minus sigma hminus) at hl
    simpa only [hl] using hv
  have hc := E7D4OriginalComponentTwistsR45.original_constituents_card
    iota sigma F (iota t * y) M J.character tau htau hJ hminus lineEquiv
    norm hnorm hclass nw hnw hswap hconj hcent label hodd
  simpa only [if_pos hfixed] using hc

include hcentral heps ht hy4 hr hrF hp hprojection hfieldCharacter hfieldProjection
  hJ hminus hline hnorm hclass hnw hswap hcomponent htau hodd in
theorem original_fixed_pair
    (rho : OrdinaryIrreducibleCharacter N) (phi delta : MulAut N)
    (embedding : N ≃* M) (label : I) (hfixed : tau label = label)
    (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H))
    (hregularForm : ∀ g : H, ∃ n : M,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr embedding delta)
    (hconstituent : Irr.LiesAbove M.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)) (J.character (iota t * y) label)) :
    Irr.ofOrdinary rho ≠ Irr.ofOrdinary (rho.pullbackOfEquiv delta) ∧
    (∀ n : N, J.character (iota t * y) label (embedding n : H) =
      rho.character n + rho.character (delta n)) ∧
    (∀ n : N, ∃ c : ℚ, rho.character n + rho.character (delta n) = (c : ℂ)) ∧
    (∀ n : N, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n)) := by
  have hcard := fixed_constituents_card iota sigma F t y M J tau htau hJ hminus
    lineEquiv hline norm hnorm hclass nw hnw hswap hcomponent hodd label hfixed
  obtain ⟨hne,htrace⟩ := E7A7OriginalPairRestrictionR44.literal_pair_sum M
    (MulAut.congr embedding delta) hregularForm (J.character (iota t * y) label)
    (Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)) hconstituent hcard
  have hdistinct : Irr.ofOrdinary rho ≠ Irr.ofOrdinary (rho.pullbackOfEquiv delta) := by
    intro he
    apply hne
    apply Irr.ext
    intro n
    rw [Irr.automorphism_apply]
    change rho.character (embedding.symm n) =
      rho.character (embedding.symm (embedding (delta (embedding.symm n))))
    rw [embedding.symm_apply_apply]
    exact congrArg (fun chi : Irr N => chi (embedding.symm n)) he
  have hrestriction : ∀ n : N, J.character (iota t * y) label (embedding n : H) =
      rho.character n + rho.character (delta n) := by
    intro n
    have hh := htrace (embedding n)
    change J.character (iota t * y) label (embedding n : H) =
      rho.character (embedding.symm (embedding n)) +
      rho.character (embedding.symm (embedding (delta (embedding.symm (embedding n))))) at hh
    simpa only [embedding.symm_apply_apply] using hh
  refine ⟨hdistinct,hrestriction,?_,?_⟩
  · exact E7D4OriginalSelectedFieldR45.original_rational_pair
      (iota := iota) (sigma := sigma) (F := F) (hcentral := hcentral)
      (t := t) (eps := eps) (heps := heps) (ht := ht) (y := y) (r := r)
      (hy4 := hy4) (hr := hr) (hrF := hrF) (M := M) (J := J)
      (weyl := weyl) (hprojection := hprojection) (rho := rho) (delta := delta)
      (embedding := embedding) (label := label) (hrestriction := hrestriction)
  · exact E7D4OriginalSelectedFieldR45.original_field_pair
      (iota := iota) (sigma := sigma) (F := F) (hcentral := hcentral)
      (t := t) (eps := eps) (heps := heps) (ht := ht) (y := y) (r := r)
      (hy4 := hy4) (hr := hr) (hrF := hrF) (M := M) (J := J)
      (weyl := weyl) (hprojection := hprojection) (fieldH := fieldH)
      (fieldLabel := fieldLabel) (p := p) (hp := hp) (hfieldCharacter := hfieldCharacter)
      (fieldWeyl := fieldWeyl) (hfieldProjection := hfieldProjection)
      (rho := rho) (phi := phi) (delta := delta) (embedding := embedding)
      (label := label) (hrestriction := hrestriction) (hfieldEmbedding := hfieldEmbedding)

end Feit.E7D4OriginalFixedPairR45
