import Feit.D4TwoFixedCentralMatchedR54
import Feit.D4TwoMovedCentralCoverR54

/-! The fixed-faithful D4(2) matched pair is attached to its actual full
character stabilizer on the same universal cover. The natural graph action
on the three central coordinates forces every stabilizer element to fix the
chosen central kernel. The original full complement identifies exactly that
point stabilizer; the constructed pair supplies the reverse invariance.
The original W(E8)/table/cover dictionaries remain internal population data. -/
noncomputable section
set_option Elab.async false
namespace Feit.D4TwoFixedCentralCoverR54
open D4TwoMovedCentralCoverR54 (graph graph_fixed_point)
open EvenDOriginalAmbientFibreR44 (normal normalEquiv)

/-- The literal point stabilizer of the original central kernel. -/
def fixedActors : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {g | g 0 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g (h 0) = 0
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    change g.symm 0 = 0
    apply g.injective
    rw [g.apply_symm_apply, hg]

variable {S U : Type} [Group S] [Group U]
  (phi : Equiv.Perm (Fin 3) →* MulAut S)
  (E : (S ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut U)

def actor : fixedActors →* MulAut U :=
  (E.toMonoidHom.comp (SemidirectProduct.inr :
    Equiv.Perm (Fin 3) →* S ⋊[phi] Equiv.Perm (Fin 3))).comp fixedActors.subtype

theorem actor_outer (project : U →* S)
    (hinner : ∀ u, E (SemidirectProduct.inl (project u)) = MulAut.conj u)
    (q : fixedActors)
    (hq : actor phi E q ∈ (MulAut.conj : U →* MulAut U).range) : q = 1 := by
  obtain ⟨u, hu⟩ := hq
  apply Subtype.ext
  have he : (SemidirectProduct.inl (project u) : S ⋊[phi] Equiv.Perm (Fin 3)) =
      SemidirectProduct.inr (q : Equiv.Perm (Fin 3)) :=
    E.injective ((hinner u).trans hu)
  exact (congrArg SemidirectProduct.right he).symm

private def ambientAction {Q : Type} [Group Q] (a : Q →* MulAut U) :
    (U ⋊[a] Q) →* MulAut U :=
  (MulAut.congr (normalEquiv a).symm).toMonoidHom.comp (conjugationAction (normal a))

private theorem ambientAction_apply {Q : Type} [Group Q] (a : Q →* MulAut U)
    (x : U ⋊[a] Q) (u : U) :
    ambientAction a x u = x.left * a x.right u * x.left⁻¹ := by
  change (x * SemidirectProduct.inl u * x⁻¹).left = _
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]

private theorem pair_stabilizer_le (chi : OrdinaryIrreducibleCharacter U)
    {C : Subgroup (MulAut U)} (P : CyclotomicMatchedPairRealization U chi C) :
    C ≤ chi.automorphismStabilizer := by
  intro alpha halpha u
  have hm : alpha ∈ P.actionGroup.map (MulAut.congr P.normalEquiv).toMonoidHom := by
    rw [P.action_image]
    exact halpha
  obtain ⟨b, hb, rfl⟩ := hm
  have h := P.pair.theta_invariant ⟨b, hb⟩ (P.normalEquiv.symm u)
  change chi.character (P.normalEquiv (b (P.normalEquiv.symm u))) =
    chi.character (P.normalEquiv (P.normalEquiv.symm u)) at h
  change chi.character (P.normalEquiv (b (P.normalEquiv.symm u))) = chi.character u
  simpa only [MulEquiv.apply_symm_apply] using h

variable (chi : OrdinaryIrreducibleCharacter U)
  (z : Fin 3 → Subgroup.center U)
  (hz : ∀ g i, graph phi E g (z i) = (z (g i) : U))
  (hvalues : ∀ i, (chi.centralCharacter (z i) : ℂ) = if i = 0 then 1 else -1)
  (project : U →* S) (hproject : Function.Surjective project)
  (hinner : ∀ u, E (SemidirectProduct.inl (project u)) = MulAut.conj u)

include hz hvalues hproject hinner in
theorem full_stabilizer
    (P : CyclotomicMatchedPairRealization U chi
      ((conjugationImage (normal (actor phi E))).map
        (MulAut.congr (normalEquiv (actor phi E)).symm).toMonoidHom)) :
    (conjugationImage (normal (actor phi E))).map
        (MulAut.congr (normalEquiv (actor phi E)).symm).toMonoidHom =
      chi.automorphismStabilizer := by
  apply le_antisymm (pair_stabilizer_le chi P)
  intro alpha halpha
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
  have hg : x.right 0 = 0 := graph_fixed_point phi E chi z hz hvalues x.right hinv
  change alpha ∈ (conjugationImage (normal (actor phi E))).map
    (MulAut.congr (normalEquiv (actor phi E)).symm).toMonoidHom
  rw [← MonoidHom.range_comp]
  refine ⟨⟨u, ⟨x.right, hg⟩⟩, ?_⟩
  change ambientAction (actor phi E) ⟨u, ⟨x.right, hg⟩⟩ = alpha
  apply MulEquiv.ext
  intro v
  rw [ambientAction_apply]
  change u * graph phi E x.right v * u⁻¹ = alpha v
  rw [← E.apply_symm_apply alpha, hsplit, MulAut.mul_apply, MulAut.conj_apply]

include hz hvalues hproject hinner in
/-- Keep the original coefficient representations and actual centre lower
group while attaching the derived full character stabilizer. -/
def preserve_pair
    (P : CyclotomicMatchedPairRealization U chi
      ((conjugationImage (normal (actor phi E))).map
        (MulAut.congr (normalEquiv (actor phi E)).symm).toMonoidHom)) :
    CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer := by
  exact { P with action_image := P.action_image.trans (full_stabilizer phi E chi z hz hvalues project hproject hinner P) }

/-- The complete fixed-central source clause on the prescribed universal
cover. The only character-table input is the precise rational extension on
the original W quotient; all matching and full-action steps are constructed. -/
theorem prescribed_cover_clause
    (simple : NonabelianFiniteSimpleGroup) (cover : FiniteUniversalCover simple)
    (chi : OrdinaryIrreducibleCharacter cover.Carrier)
    (phi : Equiv.Perm (Fin 3) →* MulAut simple.Carrier)
    (E : (simple.Carrier ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut cover.Carrier)
    (z : Fin 3 → Subgroup.center cover.Carrier)
    (hz : ∀ g i, graph phi E g (z i) = (z (g i) : cover.Carrier))
    (hvalues : ∀ i, (chi.centralCharacter (z i) : ℂ) = if i = 0 then 1 else -1)
    (hinner : ∀ u, E (SemidirectProduct.inl (cover.cover.projection u)) = MulAut.conj u)
    (hcenter : Nat.card (Subgroup.center cover.Carrier) = 4)
    {K W : Type} [Group K] [Group W]
    (pi : cover.Carrier →* K) (j : K →* W) (r : fixedActors →* W)
    (hcov : ∀ q u, j (pi (actor phi E q u)) = r q * j (pi u) * (r q)⁻¹)
    (hpi : Function.Surjective pi)
    (hcover : ∀ w : W, ∃ k q, j k * r q = w)
    (rho : OrdinaryIrreducibleCharacter K)
    (hchi : ∀ u, chi.character u = rho.character (pi u))
    (hpublished : ∃ XW : OrdinaryIrreducibleCharacter W,
      XW.field = ⊥ ∧ ∀ k, XW.character (j k) = rho.character k)
    (hBrauer : BrauerRealisationInput (cover.Carrier ⋊[actor phi E] fixedActors))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ chi.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier chi
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  letI : Finite (cover.Carrier ⋊[actor phi E] fixedActors) :=
    Finite.of_equiv (cover.Carrier × fixedActors) SemidirectProduct.equivProd.symm
  letI := cover.cover.perfect
  have hproper : Subgroup.center cover.Carrier < ⊤ :=
    PerfectCenterProperR2.center_lt_top_of_card_ne_one (by rw [hcenter]; decide)
  obtain ⟨P, _, _⟩ := D4TwoFixedCentralMatchedR54.original_fixed_relation
    (actor phi E) pi j r hcov hpi hcover rho chi hchi hpublished
    (actor_outer phi E cover.cover.projection hinner) hproper hBrauer
  let R := preserve_pair phi E chi z hz hvalues cover.cover.projection
    cover.cover.surjective hinner P
  exact ⟨TypeASourceTransportR43.restrictAction R
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((chi.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.D4TwoFixedCentralCoverR54
