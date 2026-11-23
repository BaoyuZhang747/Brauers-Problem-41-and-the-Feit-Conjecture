import Feit.EvenDOriginalFullGeometricLeviR48
import Feit.EvenDPrimitiveCoverClauseR54

/-! The original full graph-actor quotient construction on the same prescribed
cover. Its raw quotient Source contains geometric and ordinary-series data,
never a virtual character, selected lower character or matched-pair result.
The retained constructor derives the original proper Levi from the actual
two-part bounds, constructs the matched pair, and only then transports it
along the given model/cover identification and restricts its actor.

This is the A1-cubed full-actor route in split D4(q>2), not the separate
twisted 3D4 family. Actual source population, original graph/field corrections,
the A2 route and the two-preimage toral/A1 route remain INTERNAL obligations.
No new published input or whole-family claim is introduced. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDGraphGeometricCoverClauseR55
open EvenDOriginalBranchEmbeddingR46

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (D : EvenDOriginalQuotientSourceR48.Source chi H M R E s)

/-- Apply the actual original full-actor producer before same-trace transport.
The model/cover equivalence and original raw geometry stay explicit. -/
theorem prescribed_cover_clause
    (f : ℕ) (hf : 0 < f)
    (hS2 : (Nat.card S).factorization 2 = 12 * f)
    (hM2 : (Nat.card D.M).factorization 2 ≤ 3 * f)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val = MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier) (e : S ≃* cover.Carrier)
    (htrace : ∀ x, chi x = rho.character (e x))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨beta, hbeta, P, em, hcoord, hlower, hfield⟩ :=
    EvenDOriginalFullGeometricLeviR48.original_A1_cubed_Levi_full_stabilizer
      chi H M R E s D f hf hS2 hM2 hfull hBrauer
  have ht : ∀ x, chi.realization.character x = rho.character (e x) := by
    simpa only [Irr.realization_character] using htrace
  have hs : fullAmbient chi = chi.realization.automorphismStabilizer :=
    SourceConstituentConclusionAssemblyR6.automorphisms_eq_realization_stabilizer chi
  have ha : (fullAmbient chi).map (MulAut.congr e).toMonoidHom =
      rho.automorphismStabilizer := by
    rw [hs]
    exact TypeASourceTransportR43.stabilizer_map_of_trace rho e ht
  let P0 := TypeASourceTransportR43.onEquiv P rho e ht _ ha
  exact ⟨TypeASourceTransportR43.restrictAction P0
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((rho.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.EvenDGraphGeometricCoverClauseR55
