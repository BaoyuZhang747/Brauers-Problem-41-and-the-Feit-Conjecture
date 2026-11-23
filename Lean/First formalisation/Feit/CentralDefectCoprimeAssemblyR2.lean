import Feit.CentralDefectOrdinaryCoordinatesR2
import Feit.CentralDefectProjectionNormalizerR2
import Feit.RestrictionSelectedRationalR2
import Feit.SourceCoprimeMultiplicityMatchedPairR2

/-! Same-data assembly of the nontrivial outer-action branch.

The finite Sylow cover, its original representation, genuine defect group,
normalizer, actual restriction multiplicity and selected lower character are
retained. The proved coprime theorem constructs the lower extension and common
coefficient returns. The exact full preimage of the original B is exhibited
through normalEquiv.

This is a conditional assembly auxiliary, not completion of
fin:central-two-defect. E=TD, central intersection and degree-qualified unique
selection remain explicit general inputs. Their published justification still
requires the actual stable block, covering block and defect hypotheses. -/

noncomputable section
namespace Feit.CentralDefectSylowCoverR2

variable {T V K : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [Field K] [CharP K 2]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))


variable (D : Subgroup (Ambient χ R hχ hfaithful B))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Construct a single lower character, lower extension and matched pair for
the already constructed upper representation. Rationality makes the common
return valid for every automorphism of the concrete cyclotomic closure. -/
theorem exists_coprime_matched_pair_from_actual_defect
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) [Nontrivial B]
    (hZ : Nat.card (Subgroup.center T) = 2) (hrational : χ.field = ⊥)
    (b : ModularBlocks.Block K (Ambient χ R hχ hfaithful B))
    (hD : ActualBrauerProjectionR2.IsDefectGroupByProjection 2 b D)
    (hfactor : (normal χ R hχ hfaithful B) ⊔ D = ⊤)
    (hintersection : (normal χ R hχ hfaithful B) ⊓ D ≤ (Subgroup.center (normal χ R hχ hfaithful B)).map ((normal χ R hχ hfaithful B)).subtype)
    (degreeType : ℕ → Prop)
    (hselection : ∃! ψ : Irr ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B)),
      Odd (RestrictionSelectedRationalR2.multiplicity (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)) ψ) ∧ degreeType ψ.degree)
    (hE : BrauerRealisationInput (Ambient χ R hχ hfaithful B)) (hH : BrauerRealisationInput (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D))
    (hM : BrauerRealisationInput ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B))) :
    (conjugationImage (normal χ R hχ hfaithful B)).map
        (MulAut.congr (normalEquiv χ R hχ hfaithful B).symm).toMonoidHom =
      B.comap (outerAutomorphismMap T) ∧
    ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B)) < (normal χ R hχ hfaithful B) ∧
    ∃ ψ : Irr ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B)),
      Odd (RestrictionSelectedRationalR2.multiplicity (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)) ψ) ∧ degreeType ψ.degree ∧
      ψ.field = ⊥ ∧
      (∀ h : (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D), ∀ m : ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B)),
        ψ (CoprimeMultiplicitySourceGeometryR2.intersectionAction (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) h m) = ψ m) ∧
      ∃ Y : OrdinaryIrreducibleCharacter (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D),
        (∀ m : ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B)), Y.character ⟨m.val, m.property.2⟩ = ψ m) ∧
        ∃ P : CyclotomicMatchedPairData (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) (normalOrdinary χ R hχ hfaithful B) (conjugationImage (normal χ R hχ hfaithful B)),
          P.alpha = ψ.realization ∧
          (∀ g : (Ambient χ R hχ hfaithful B), (P.upper.character g : ℂ) =
            (representation χ R hχ hfaithful B).character g) ∧
          (∀ t : T, (P.upper.character (embedding χ R hχ hfaithful B t) : ℂ) = χ t) ∧
          (∀ h : (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D), (P.lower.character h : ℂ) = Y.character h) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            Nonempty (CyclotomicCommonReturn (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) P.upper P.lower σ)) := by
  have hgeo := source_normalizer_geometry_of_actual_defect χ R hχ hfaithful B
    hB hBtwo hZ b D hD hfactor hintersection
  have hρrat : ((Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B))).field = ⊥ := by
    rw [Irr.field_ofOrdinary, normalOrdinary_field, hrational]
  obtain ⟨ψ, ⟨⟨hodd, hdegree⟩, hψrat, hψinv⟩, _⟩ :=
    RestrictionSelectedRationalR2.exists_unique_selected_of_extension (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B))
      (Irr.ofOrdinary (ambientOrdinary χ R hχ hfaithful B))
      (ambientOrdinary_normal χ R hχ hfaithful B) hρrat hM degreeType hselection
  let m := RestrictionSelectedRationalR2.multiplicity (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)) ψ
  have hsupp : (normal χ R hχ hfaithful B) ⊔ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) = ⊤ := CentralDefectNormalizerGeometryR2.supplement (normal χ R hχ hfaithful B) D hfactor
  have hQ : IsPGroup 2 ((CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) ⧸ ((normal χ R hχ hfaithful B)).subgroupOf (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D)) :=
    (quotient_isTwoGroup χ R hχ hfaithful B).of_equiv
      (CoprimeMultiplicitySourceGeometryR2.quotientEquiv (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) hsupp).symm
  have hpair : characterInnerProduct ψ.realization.character
      (fun x : ((normal χ R hχ hfaithful B) ⊓ (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) : Subgroup (Ambient χ R hχ hfaithful B)) => ((normalOrdinary χ R hχ hfaithful B)).character ⟨x.val, x.property.1⟩) = (m : ℂ) := by
    rw [Irr.realization_character]
    exact RestrictionSelectedRationalR2.multiplicity_pairing (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D) (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)) ψ
  have hfields : ((normalOrdinary χ R hχ hfaithful B)).field ≤ ψ.realization.field := by
    rw [normalOrdinary_field, hrational, Irr.realization_field, hψrat]
  obtain ⟨Y, hY, P, hP, hupper, hlower⟩ :=
    CoprimeMultiplicitySourceGeometryR2.exists_source_matched_pair (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower (E := (Ambient χ R hχ hfaithful B)) D)
      (ambientOrdinary χ R hχ hfaithful B) (normalOrdinary χ R hχ hfaithful B) ψ.realization
      hsupp hgeo.centralizer_le hgeo.lower_proper 2 m Nat.prime_two hodd.coprime_two_right hQ
      (ambientOrdinary_normal χ R hχ hfaithful B)
      (by simpa only [Irr.realization_character] using hψinv) hpair hfields hE hH
  refine ⟨conjugationImage_eq_full_preimage χ R hχ hfaithful B hB hBtwo,
    hgeo.lower_proper, ψ, hodd, hdegree, hψrat, hψinv, Y, ?_, P, hP, ?_, ?_, hlower, ?_⟩
  · simpa only [Irr.realization_character] using hY
  · intro g
    exact (hupper g).trans (congrFun (ambientOrdinary_character χ R hχ hfaithful B) g)
  · intro t
    exact (hupper _).trans (ambientOrdinary_embedding χ R hχ hfaithful B t)
  · intro σ
    apply P.coefficient_returns σ
    intro x hx
    rw [hP, Irr.realization_field, hψrat] at hx
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
    have hxq : x = algebraMap ℚ cyclotomicClosure q := Subtype.ext hq.symm
    rw [hxq]
    exact σ.commutes q

end Feit.CentralDefectSylowCoverR2
