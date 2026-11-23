import Feit.E7OrderFourOriginalPairedR46

/-! Original order-four proposition, the paired stabilizers in (ii) and
(iii). The SAME original Jordan constituent gives a distinct diagonal
mate and a field-stable pair sum. The cited diagonal/field factorization
then proves individual field fixation and the exact inner-field actor.
Neither individual fixation nor a stabilizer equality is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderFourOriginalStabilizersR46
open E7D4OriginalFamilyInputsR46 E7OrderFourOriginalLabelsR46
open E7OrderFourOriginalCensusR46 E7A7OriginalFamilyR44
open CyclicAutomorphismAmbient

variable {N I : Type} [Group N] [Fintype N] {tau : I → I}

theorem fixed_stabilizer (P : FamilySource N I tau) (chi : Irr N)
    (label : I) (hfixed : tau label = label)
    (hconstituent : Irr.LiesAbove P.jdM.subtype
      (VirtualFiberProduct.pullbackIrr P.jdEmbedding.symm chi)
      (P.jdJ.character (P.jdIota P.jdT * P.jdY) label)) :
    (∀ n, chi (P.phi n) = chi n) ∧
      characterStabilizer chi = (CyclicLiftSourceTransportR14.action P.phi).range := by
  obtain ⟨hdistinct, _htrace, _hrational, hsum⟩ :=
    E7D4OriginalFixedPairR45.original_fixed_pair
      (iota := P.jdIota) (sigma := P.jdSigma) (F := P.jdF)
      (hcentral := P.jdHcentral) (t := P.jdT) (eps := P.jdEps)
      (heps := P.jdHeps) (ht := P.jdHt) (y := P.jdY)
      (r := P.jdR) (hy4 := P.jdHy4) (hr := P.jdHr)
      (hrF := P.jdHrF) (M := P.jdM) (J := P.jdJ)
      (weyl := P.jdWeyl) (hprojection := P.jdHprojection)
      (fieldH := P.jdFieldH) (fieldLabel := P.jdFieldLabel)
      (p := P.p) (hp := P.hodd) (hfieldCharacter := P.jdHfieldCharacter)
      (fieldWeyl := P.jdFieldWeyl) (hfieldProjection := P.jdHfieldProjection)
      (tau := tau) (htau := P.jdHtau) (hJ := P.jdHJ)
      (hminus := P.jdHminus) (lineEquiv := P.jdLineEquiv) (hline := P.jdHline)
      (norm := P.jdNorm) (hnorm := P.jdHnorm) (hclass := P.jdHclass)
      (nw := P.jdNw) (hnw := P.jdHnw) (hswap := P.jdHswap)
      (hcomponent := P.jdHcomponent) (hodd := P.jdHodd)
      (rho := chi.realization) (phi := P.phi) (delta := P.delta)
      (embedding := P.jdEmbedding) (label := label) (hfixed := hfixed)
      (hfieldEmbedding := P.jdHfieldEmbedding) (hregularForm := P.jdHregularForm)
      (hconstituent := hconstituent)
  have hne : ¬ ∀ n, chi.realization.character (P.delta n) = chi.realization.character n := by
    intro he
    apply hdistinct
    apply Irr.ext
    intro n
    exact (he n).symm
  have hf := E7DiagonalPairFieldActorR44.field_fixed P.phi P.delta chi.realization
    (P.hfactor chi.realization) P.hsquare hne hsum
  have hs := E7DiagonalPairFieldActorR44.full_stabilizer P.phi P.delta chi.realization
    P.hform (P.hfactor chi.realization) P.hsquare hne hsum
  rw [Irr.ofOrdinary_realization chi] at hs
  refine ⟨?_, hs⟩
  simpa only [Irr.realization_character] using hf

/-- Exactly the split paired twenty have their original inner-field actor. -/
theorem original_split_paired_stabilizers (P : FamilySource N SplitLabel component) :
    Nat.card (originalSeries P.jdEmbedding (pairedSeries P.componentSource)) = 20 ∧
      ∀ chi ∈ originalSeries P.jdEmbedding (pairedSeries P.componentSource),
        (∀ n, chi (P.phi n) = chi n) ∧
          characterStabilizer chi = (CyclicLiftSourceTransportR14.action P.phi).range := by
  refine ⟨(original_split_partition_on_group P.componentSource P.jdEmbedding).2.2.1, ?_⟩
  rintro chi ⟨i, hi⟩
  exact fixed_stabilizer P chi (pairedLabel i) (paired_fixed i) hi

/-- Every twisted character has the same original inner-field stabilizer. -/
theorem original_twisted_stabilizers (P : FamilySource N TwistedLabel id) :
    Nat.card (originalSeries P.jdEmbedding P.EN) = 20 ∧
      ∀ chi ∈ originalSeries P.jdEmbedding P.EN,
        (∀ n, chi (P.phi n) = chi n) ∧
          characterStabilizer chi = (CyclicLiftSourceTransportR14.action P.phi).range := by
  refine ⟨(E7OrderFourOriginalPairedR46.original_twisted_paired20 P).1, ?_⟩
  intro chi hchi
  obtain ⟨label, hi⟩ := P.hFrom _ hchi
  exact fixed_stabilizer P chi label rfl hi

end Feit.E7OrderFourOriginalStabilizersR46
