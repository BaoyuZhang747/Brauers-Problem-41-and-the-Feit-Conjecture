import Feit.OddDOriginalSupportSaturationR54
import Feit.FiniteHeisenbergValuesR2
import Feit.CliffordSubgroupCorrespondence
import Feit.CentralCharacter

/-! Original odd-D degree and irreducibility attachment on the same projector.
Only the base-centre scalar is imposed on the whole space. After selecting an
actual irreducible constituent, its own full central character is used in the
retained finite Heisenberg degree theorem. Thus the two possible full-centre
characters in case B are not collapsed. Actual commutator witnesses and the
centre index remain original geometric data; no degree or irreducibility
conclusion is supplied. -/
noncomputable section
set_option Elab.async false
open scoped commutatorElement
namespace Feit.OddDOriginalProjectorConstituentR54

section FiniteRestriction
variable {B Z W : Type*} [Group B] [Finite B] [Group Z]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (sigma : Representation ℂ B W) (z : Z →* Subgroup.center B) (lambda : Z →* ℂˣ)
  (hscalar : ∀ c : Z, sigma (z c : B) =
    (lambda c : ℂ) • (1 : Module.End ℂ W))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)

include hscalar in
private theorem constituent_base_scalar (chi : OrdinaryIrreducibleCharacter B)
    (f : Representation.IntertwiningMap chi.representation sigma) (hf : f ≠ 0) :
    chi.centralCharacter.comp z = lambda := by
  letI : Representation.IsIrreducible chi.representation := chi.irreducible
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  apply MonoidHom.ext
  intro c
  apply Units.ext
  have hs : chi.representation (z c : B) =
      (lambda c : ℂ) • (1 : Module.End ℂ (Fin chi.dimension → ℂ)) := by
    apply LinearMap.ext
    intro v
    apply hinj
    rw [f.isIntertwining]
    change sigma (z c : B) (f v) = f ((lambda c : ℂ) • v)
    rw [hscalar]
    simp
  have he := (chi.representation_center (z c)).symm.trans hs
  have hv := congrArg (fun A : Module.End ℂ (Fin chi.dimension → ℂ) =>
    A (fun _ => 1) ⟨0, chi.degree_pos⟩) he
  simpa using hv

include hscalar hcomm hpair hindex in
/-- The actual same-space constituent has the degree forced by the original
commutator pairing and the FULL-centre index. -/
theorem exists_original_constituent :
    ∃ chi : OrdinaryIrreducibleCharacter B,
      ∃ f : Representation.IntertwiningMap chi.representation sigma,
        f ≠ 0 ∧ chi.degree = d := by
  obtain ⟨chi, f, hf⟩ := exists_ordinary_irreducible_intertwiner sigma
  have hbase := constituent_base_scalar sigma z lambda hscalar chi f hf
  have hinv (u : B) (c : Subgroup.center B) :
      chi.centralCharacter (conjugationAction (Subgroup.center B) u c) =
        chi.centralCharacter c := by
    apply congrArg chi.centralCharacter
    apply Subtype.ext
    change u * (c : B) * u⁻¹ = (c : B)
    rw [Subgroup.mem_center_iff.mp c.property u]
    simp
  have hradical (u : B) (hu : u ∉ Subgroup.center B) :
      ∃ v : B, chi.centralCharacter ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1 := by
    obtain ⟨v, c, hc, hn⟩ := hpair u hu
    refine ⟨v, ?_⟩
    have he : (⟨⁅u, v⁆, hcomm u v⟩ : Subgroup.center B) = z c :=
      Subtype.ext hc.symm
    rw [he]
    have hv : chi.centralCharacter (z c) = lambda c :=
      DFunLike.congr_fun hbase c
    rwa [hv]
  have habove : ∃ g : Representation.IntertwiningMap
      (linearCharacterRepresentation chi.centralCharacter)
      (chi.representation.comp (Subgroup.center B).subtype), g ≠ 0 := by
    apply CliffordSubgroupCorrespondence.above_of_scalar
      (Subgroup.center B).subtype chi
      (OrdinaryIrreducibleCharacter.ofLinearCharacter chi.centralCharacter)
    intro c
    simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
      Subgroup.subtype_apply] using
      chi.representation_center c
  have hd := FiniteHeisenbergValuesR2.degree_sq (Subgroup.center B)
    chi.centralCharacter hinv hcomm hradical chi habove
  refine ⟨chi, f, hf, ?_⟩
  rw [hindex] at hd
  nlinarith

include hscalar hcomm hpair hindex in
/-- An actual constituent injection gives the lower bound used in the
weighted original packet saturation. -/
theorem original_dimension_lower_bound : d ≤ Module.finrank ℂ W := by
  obtain ⟨chi, f, hf, hd⟩ :=
    exists_original_constituent sigma z lambda hscalar hcomm hpair d hindex
  letI : Representation.IsIrreducible chi.representation := chi.irreducible
  have hi : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have he := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hi
  rw [← hd]
  simpa [OrdinaryIrreducibleCharacter.degree] using he

include hscalar hcomm hpair hindex in
/-- Equality with the original saturated dimension turns that SAME injection
into an equivalence; irreducibility is derived for the entire space. -/
theorem original_irreducible_of_dimension (hdim : Module.finrank ℂ W = d) :
    Representation.IsIrreducible sigma := by
  obtain ⟨chi, f, hf, hd⟩ :=
    exists_original_constituent sigma z lambda hscalar hcomm hpair d hindex
  letI : Representation.IsIrreducible chi.representation := chi.irreducible
  have hi : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have he : Module.finrank ℂ (Fin chi.dimension → ℂ) = Module.finrank ℂ W := by
    simpa [OrdinaryIrreducibleCharacter.degree, hdim] using hd
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
      (f := f.toLinearMap)).mp hi
  exact isIrreducible_of_representationEquiv (f.ofBijective ⟨hi, hs⟩).symm
end FiniteRestriction

section OriginalProjector
variable {N V B Z : Type} [Group N] [Finite N] [Group B] [Finite B] [Group Z]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ N V) (U : Subgroup N) (theta : Irr U)
  (i : B →* SelectorStabilizerGeometryR2.originalLower U theta)
  (z : Z →* Subgroup.center B) (lambda : Z →* ℂˣ)
variable
  (hpos : 0 < Module.finrank ℂ (IsotypicStabilizerTraceR2.space R U theta))
  (hscalar : ∀ c : Z, (((SourceSelectorCoverR2.betaRepresentation R U theta)).comp i) (z c : B) =
    (lambda c : ℂ) • (1 : Module.End ℂ (IsotypicStabilizerTraceR2.space R U theta)))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)

include hpos hscalar hcomm hpair hindex in
/-- The literal original projector dimension, on the SAME R/U/theta. -/
theorem projector_dimension_lower_bound : d ≤ Module.finrank ℂ (IsotypicStabilizerTraceR2.space R U theta) := by
  letI : Nontrivial (IsotypicStabilizerTraceR2.space R U theta) := Module.finrank_pos_iff.mp hpos
  exact original_dimension_lower_bound (((SourceSelectorCoverR2.betaRepresentation R U theta)).comp i) z lambda hscalar hcomm hpair d hindex

include hpos hscalar hcomm hpair hindex in
/-- The finite Clifford subgroup already acts irreducibly on the saturated
projector. Hence so does its original full stabilizer action. -/
theorem projector_irreducible_of_dimension (hdim : Module.finrank ℂ (IsotypicStabilizerTraceR2.space R U theta) = d) :
    Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation R U theta) := by
  letI : Nontrivial (IsotypicStabilizerTraceR2.space R U theta) := Module.finrank_pos_iff.mp hpos
  letI : Representation.IsIrreducible (((SourceSelectorCoverR2.betaRepresentation R U theta)).comp i) :=
    original_irreducible_of_dimension (((SourceSelectorCoverR2.betaRepresentation R U theta)).comp i) z lambda hscalar hcomm hpair d hindex hdim
  exact WreathTensor.irreducible_of_comp (SourceSelectorCoverR2.betaRepresentation R U theta) i
end OriginalProjector

end Feit.OddDOriginalProjectorConstituentR54
