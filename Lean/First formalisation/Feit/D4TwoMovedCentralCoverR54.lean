import Feit.RationalInnerMatchedPairR2
import Feit.TensorCentralInvariance
import Feit.PerfectCenterProperR2
import Feit.TypeASourceTransportR43
import Feit.ChiefFactorSource
import Mathlib.GroupTheory.SemidirectProduct

/-! The moved faithful rows of the original D4(2) cover. The three actual
central sign coordinates, their natural graph permutation, and the literal
moved-row trace derive the full inner stabilizer. The retained rational
inner realization then has the original centre as lower group. No computed
stabilizer or matched-pair conclusion is supplied as an input. The original
table/cover coordinate dictionary remains internal; fixed rows are separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.D4TwoMovedCentralCoverR54

theorem point_stabilizer_three (g : Equiv.Perm (Fin 3)) (h : g 0 = 0) :
    g = 1 ∨ g = Equiv.swap 1 2 := by
  revert g
  decide

variable {S U : Type} [Group S] [Group U]
  (phi : Equiv.Perm (Fin 3) →* MulAut S)
  (E : (S ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut U)

def graph (g : Equiv.Perm (Fin 3)) : MulAut U := E (SemidirectProduct.inr g)

variable (chi : OrdinaryIrreducibleCharacter U)
  (z : Fin 3 → Subgroup.center U)
  (hz : ∀ g i, graph phi E g (z i) = (z (g i) : U))
  (hvalues : ∀ i, (chi.centralCharacter (z i) : ℂ) = if i = 0 then 1 else -1)

include hz hvalues in
theorem graph_fixed_point (g : Equiv.Perm (Fin 3))
    (hinv : ∀ u, chi.character (graph phi E g u) = chi.character u) : g 0 = 0 := by
  have hc := chi.centralCharacter_invariant_of_character_invariant
    (graph phi E g) hinv (z 0)
  have hcz : centerMapOfSurjective (graph phi E g).toMonoidHom
      (graph phi E g).surjective (z 0) = z (g 0) := Subtype.ext (hz g 0)
  rw [hcz] at hc
  have he := congrArg (fun c : ℂˣ => (c : ℂ)) hc
  rw [hvalues, hvalues] at he
  by_contra hn
  norm_num [hn] at he

variable (project : U →* S) (hproject : Function.Surjective project)
  (hinner : ∀ u, E (SemidirectProduct.inl (project u)) = MulAut.conj u)
  (hmoved : ∃ u, chi.character (graph phi E (Equiv.swap 1 2) u) ≠ chi.character u)

include hz hvalues hproject hinner hmoved in
theorem stabilizer_eq_inner : chi.automorphismStabilizer = innerAutomorphisms U := by
  apply le_antisymm
  · intro alpha halpha
    let x := E.symm alpha
    obtain ⟨u, hu⟩ := hproject x.left
    have hsplit : E x = MulAut.conj u * graph phi E x.right := by
      rw [← SemidirectProduct.inl_left_mul_inr_right x, E.map_mul, ← hu, hinner]
      rfl
    have hinv : ∀ v, chi.character (graph phi E x.right v) = chi.character v := by
      intro v
      have h : chi.character (E x v) = chi.character v := by
        simpa only [x, E.apply_symm_apply] using halpha v
      rw [hsplit, MulAut.mul_apply, MulAut.conj_apply, chi.character_conj] at h
      exact h
    have hg := point_stabilizer_three x.right
      (graph_fixed_point phi E chi z hz hvalues x.right hinv)
    rcases hg with hg | hg
    · refine ⟨u, ?_⟩
      change MulAut.conj u = alpha
      rw [← E.apply_symm_apply alpha, hsplit, hg]
      simp [graph]
    · obtain ⟨v, hv⟩ := hmoved
      exact (hv (by simpa only [hg] using hinv v)).elim
  · rintro alpha ⟨u, rfl⟩
    exact fun v => chi.character_conj v u

variable [Finite U]

include hz hvalues hproject hinner hmoved in
theorem original_moved_relation (hrat : chi.field = ⊥)
    (hproper : Subgroup.center U < ⊤) (hBrauer : BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer,
      P.pair.alpha.field = ⊥ ∧
      (P.lower.subgroupOf P.normal).map P.normalEquiv.toMonoidHom = Subgroup.center U := by
  rw [stabilizer_eq_inner phi E chi z hz hvalues project hproject hinner hmoved]
  refine ⟨RationalInnerMatchedPairR2.realization chi hrat hproper hBrauer,
    RationalInnerMatchedPairR2.realization_lower_field chi hrat hproper hBrauer, ?_⟩
  change ((FiniteCyclicCarrier.carrier (Subgroup.center U) (1 : U)).subgroupOf
    (⊤ : Subgroup U)).map (⊤ : Subgroup U).subtype = Subgroup.center U
  rw [RationalInnerMatchedPairR2.identity_carrier]
  exact Subgroup.map_subgroupOf_eq_of_le le_top

/-- On the actual exceptional universal cover, properness follows from its
perfectness and centre of order four. The original nilpotent outer subgroup
is prescribed; its full preimage is retained. -/
theorem prescribed_cover_clause (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (chi : OrdinaryIrreducibleCharacter cover.Carrier)
    (phi : Equiv.Perm (Fin 3) →* MulAut simple.Carrier)
    (E : (simple.Carrier ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut cover.Carrier)
    (z : Fin 3 → Subgroup.center cover.Carrier)
    (hz : ∀ g i, graph phi E g (z i) = (z (g i) : cover.Carrier))
    (hvalues : ∀ i, (chi.centralCharacter (z i) : ℂ) = if i = 0 then 1 else -1)
    (hinner : ∀ u, E (SemidirectProduct.inl (cover.cover.projection u)) = MulAut.conj u)
    (hmoved : ∃ u, chi.character (graph phi E (Equiv.swap 1 2) u) ≠ chi.character u)
    (hcenter : Nat.card (Subgroup.center cover.Carrier) = 4)
    (hrat : chi.field = ⊥) (hBrauer : BrauerRealisationInput cover.Carrier)
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ chi.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier chi
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  letI := cover.cover.perfect
  have hproper : Subgroup.center cover.Carrier < ⊤ :=
    PerfectCenterProperR2.center_lt_top_of_card_ne_one
      (hcenter ▸ (by decide : (4 : ℕ) ≠ 1))
  obtain ⟨P, _, _⟩ := original_moved_relation phi E chi z hz hvalues
    cover.cover.projection cover.cover.surjective hinner hmoved hrat hproper hBrauer
  exact ⟨TypeASourceTransportR43.restrictAction P
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((chi.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.D4TwoMovedCentralCoverR54
