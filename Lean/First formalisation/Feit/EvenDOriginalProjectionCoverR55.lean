import Feit.EvenDPrimitiveCoverClauseR54
import Feit.TrialityTrivialMultiplierCoverR55

/-! The nonexceptional characteristic-two EDF3 application uses the actual
universal covering projection. Its precise multiplier input applies to
q=2^f, f>0, n>=4, both D signs, excluding split D4(2); it must not be used
for an arbitrary odd-characteristic D group or the exceptional D4(2) cover.

The generic projection equivalence has already been proved. Here the
original model-to-simple identification determines the model-to-cover map,
and the prescribed ordinary character determines its exact model character.
The original primitive factory is applied to raw data for that character.
No arbitrary model-to-cover isomorphism, trace comparison, matched pair or
all-character case inhabitant is an input. Actual model identification,
multiplier applicability and original raw population remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalProjectionCoverR55

variable (simple : NonabelianFiniteSimpleGroup.{0})
  (cover : FiniteUniversalCover simple)
  (hM : FixedCoverDerivedR36.TrivialMultiplierInput simple.Carrier)
  {N : Type} [Group N] [Finite N] (model : N ≃* simple.Carrier)

/-- The map is determined by the actual projection of the given cover. -/
def modelCoverEquiv : N ≃* cover.Carrier :=
  model.trans (TrialityTrivialMultiplierCoverR55.coverEquiv simple cover hM).symm

theorem projection_modelCoverEquiv (x : N) :
    cover.cover.projection (modelCoverEquiv simple cover hM model x) = model x := by
  change (TrialityTrivialMultiplierCoverR55.coverEquiv simple cover hM)
    ((TrialityTrivialMultiplierCoverR55.coverEquiv simple cover hM).symm (model x)) = model x
  exact (TrialityTrivialMultiplierCoverR55.coverEquiv simple cover hM).apply_symm_apply _

/-- The prescribed representation is pulled back, with no new choice. -/
def modelOrdinary (rho : OrdinaryIrreducibleCharacter cover.Carrier) :
    OrdinaryIrreducibleCharacter N :=
  rho.pullbackOfEquiv (modelCoverEquiv simple cover hM model)

theorem modelOrdinary_character (rho : OrdinaryIrreducibleCharacter cover.Carrier) (x : N) :
    (modelOrdinary simple cover hM model rho).character x =
      rho.character (modelCoverEquiv simple cover hM model x) := rfl

/-- Construct the primitive original-model witness at the derived character,
then transport that same witness to the prescribed cover and full preimage. -/
theorem primitive_prescribed_cover_clause
    (rho : OrdinaryIrreducibleCharacter cover.Carrier)
    (data : EvenDPrimitiveCoverClauseR54.Data N
      (Irr.ofOrdinary (modelOrdinary simple cover hM model rho)))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨P⟩ := EvenDPrimitiveCoverClauseR54.relation data
  let P0 := IrrSourceConditionAssemblyR54.ordinaryFullOfIrr
    (modelOrdinary simple cover hM model rho) P
  let e := modelCoverEquiv simple cover hM model
  have ht : ∀ x, (modelOrdinary simple cover hM model rho).character x =
      rho.character (e x) := fun _ => rfl
  let P1 := TypeASourceTransportR43.onEquiv P0 rho e ht rho.automorphismStabilizer
    (TypeASourceTransportR43.stabilizer_map_of_trace rho e ht)
  exact ⟨TypeASourceTransportR43.restrictAction P1
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((rho.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.EvenDOriginalProjectionCoverR55
