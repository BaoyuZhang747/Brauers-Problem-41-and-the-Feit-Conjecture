import Feit.E7A7OriginalBothMatchedR45

/-! Every displayed original A7 clause on the same two signed families.
The retained regular restriction has exactly two constituents. Its literal
diagonal pair and the same shifted uniform field source give the missing
explicit inner-field stabilizer equality. The existing R45 census, matched
realizations and central signs are reused. Faithfulness is asserted only
on the centre, as in the manuscript. Original source applicability remains
separate; no stabilizer, character count or matched outcome is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalSourceConclusionR50
open E7A7OriginalFamilyInputsR45 E7A7OriginalBothMatchedR45
open E7A7OriginalFamilyR44 CyclicAutomorphismAmbient

variable {N : Type} [Group N] [Fintype N]

theorem original_stabilizer (P : FamilySource N) (chi : Irr N)
    (hchi : chi ∈ originalSeries P.embedding P.EN) :
    characterStabilizer chi = (CyclicLiftSourceTransportR14.action P.phi).range := by
  obtain ⟨label, hconstituent⟩ := P.hcover
    (VirtualFiberProduct.pullbackIrr P.embedding.symm chi) hchi
  have hcard := E7A7OriginalSelfTwistsR44.original_constituents_card
    P.iotaDual P.sigmaDual P.Fdual (P.iotaDual P.tauDual * P.y) P.M P.J label
    P.hminusDual P.lineEquiv P.hline P.normDual P.hnormDual
    (fun c hc => P.hclass c label label hc) P.inverter P.hinverterF P.hswap P.hscalarOdd
  obtain ⟨hne, htrace⟩ := E7A7OriginalPairRestrictionR44.literal_pair_sum P.M
    (MulAut.congr P.embedding P.delta) P.hregularForm
    (P.J.character (P.iotaDual P.tauDual * P.y) label)
    (VirtualFiberProduct.pullbackIrr P.embedding.symm chi) hconstituent hcard
  have hdiagonal : ¬ ∀ n, chi.realization.character (P.delta n) =
      chi.realization.character n := by
    intro he
    apply hne
    apply Irr.ext
    intro n
    simp only [Irr.automorphism_apply, MulEquiv.symm_symm,
      VirtualFiberProduct.pullbackIrr_apply]
    change chi (P.embedding.symm n) =
      chi (P.embedding.symm (P.embedding (P.delta (P.embedding.symm n))))
    rw [P.embedding.symm_apply_apply]
    simpa only [Irr.realization_character] using (he (P.embedding.symm n)).symm
  have hrestriction : ∀ n : N,
      P.J.character (P.iotaDual P.tauDual * P.y) label (P.embedding n : P.H) =
        chi.realization.character n + chi.realization.character (P.delta n) := by
    intro n
    have ht := htrace (P.embedding n)
    simp only [VirtualFiberProduct.pullbackIrr_apply] at ht
    change P.J.character (P.iotaDual P.tauDual * P.y) label (P.embedding n : P.H) =
      chi (P.embedding.symm (P.embedding n)) +
        chi (P.embedding.symm (P.embedding (P.delta (P.embedding.symm (P.embedding n))))) at ht
    simpa only [P.embedding.symm_apply_apply, Irr.realization_character] using ht
  have hpair := E7A7OriginalCharacterSourceR44.field_pair
    (iota := P.iotaDual) (sigma := P.sigmaDual) (F := P.Fdual)
    (hcentral := P.hcentralDual) (tau := P.tauDual) (eps := P.epsDual)
    (heps := P.hepsDual) (htau := P.htauDual) (y := P.y) (inverter := P.inverter)
    (hy4 := P.hy4) (hinverter := P.hinverter) (hinverterF := P.hinverterF)
    (M := P.M) (J := P.J) (fieldH := P.fieldH) (fieldLabel := P.fieldLabel)
    (p := P.p) (hp := P.hodd) (hfieldCharacter := P.hfieldCharacter)
    (cover := P.cover) (hres := P.hres) (weylCharacter := P.weylCharacter)
    (R := P.R) (scale := P.scale) (shift := P.shift) (hformula := P.hformula)
    (fieldV := P.fieldV) (weyl := P.weyl) (hshift := P.hshift)
    (hfieldUnipotent := P.hfieldUnipotent) (hfieldR := P.hfieldR)
    (rho := chi.realization) (phi := P.phi) (delta := P.delta)
    (embedding := P.embedding) (label := label)
    (hrestriction := hrestriction) (hfieldEmbedding := P.hfieldEmbedding)
  have hs := E7DiagonalPairFieldActorR44.full_stabilizer P.phi P.delta chi.realization
    P.hform (P.hfactor chi.realization) P.hsquare hdiagonal hpair
  simpa only [Irr.ofOrdinary_realization] using hs

theorem original_a7_all_clauses (q : ℕ) (hq : Odd q)
    (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (split : SignedSource N zN q ((q - 1) / 2))
    (unitary : SignedSource N zN q ((q + 1) / 2)) :
    Nat.card split.series = 44 ∧ Nat.card unitary.series = 44 ∧
    Disjoint split.series unitary.series ∧
    Nat.card (split.series ∪ unitary.series : Set (Irr N)) = 88 ∧
    (∀ chi ∈ split.series,
      split.Matched chi ∧
      characterStabilizer chi = (CyclicLiftSourceTransportR14.action split.family.phi).range ∧
      chi zN.val / chi 1 = (-1 : ℂ) ^ ((q - 1) / 2)) ∧
    (∀ chi ∈ unitary.series,
      unitary.Matched chi ∧
      characterStabilizer chi = (CyclicLiftSourceTransportR14.action unitary.family.phi).range ∧
      chi zN.val / chi 1 = (-1 : ℂ) ^ ((q + 1) / 2)) ∧
    ∃ positive negative : Set (Irr N),
      positive ∪ negative = split.series ∪ unitary.series ∧
      Disjoint positive negative ∧ Nat.card positive = 44 ∧ Nat.card negative = 44 ∧
      (∀ chi ∈ positive, chi.realization.centralCharacter = 1) ∧
      (∀ chi ∈ negative, Function.Injective
        (chi.realization.representation.comp (Subgroup.center N).subtype)) := by
  have hs := split.signSource.signed hzN split.family.hZ
  have hu := unitary.signSource.signed hzN unitary.family.hZ
  obtain ⟨hd, hc, _⟩ := original_all88 q hq zN hzN split unitary
  refine ⟨hs.1, hu.1, hd, hc, ?_, ?_,
    original_44_central_types q hq zN hzN split unitary⟩
  · intro chi hchi
    exact ⟨split.matched chi hchi, original_stabilizer split.family chi hchi,
      (hs.2 ⟨chi, hchi⟩).1⟩
  · intro chi hchi
    exact ⟨unitary.matched chi hchi, original_stabilizer unitary.family chi hchi,
      (hu.2 ⟨chi, hchi⟩).1⟩

set_option pp.maxSteps 20000 in
#check original_stabilizer
set_option pp.maxSteps 20000 in
#check original_a7_all_clauses
end Feit.E7A7OriginalSourceConclusionR50
