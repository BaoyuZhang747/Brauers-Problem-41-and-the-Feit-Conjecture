import Feit.OddDOriginalLiteralIncidenceR55
import Feit.IsotypicConstituentProjectorR4
import Feit.MatchedTensorNormal

/-! The case-B conclusion of odd_d_equal_cusps.tex334-347, on the SAME
literal projector space. A genuine constituent map embeds its projector
range into the total range. Ordinary nonnegative multiplicities therefore
bound its character by the already constructed two-character total. The
actual incidence bijection separates the two enriched indices and removes
the other character. No projected irreducibility or incidence covariance is
assumed. The same-W two-character identity comes from the retained original
Taylor/Lang construction; its geometric population, the two index
identifications and their coordinate maps remain INTERNAL applications. -/
noncomputable section
open scoped Classical
set_option Elab.async false
namespace Feit.OddDOriginalCaseBProjectedR55
open Representation IsotypicStabilizerTraceR2

private theorem coefficient_le_of_injective
    {D V W : Type} [Group D] [Finite D]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (P : Representation ℂ D V) (Q : Representation ℂ D W)
    (f : IntertwiningMap P Q) (hf : Function.Injective f) (eta : Irr D) :
    OrdinaryVirtualExpansionR2.character P eta ≤
      OrdinaryVirtualExpansionR2.character Q eta := by
  let post := IntertwiningMap.llcomp eta.realization.representation P Q f
  have hi : Function.Injective post := by
    intro a b hab
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply hf
    exact congrArg (fun t : IntertwiningMap eta.realization.representation Q => t v) hab
  have hd := LinearMap.finrank_le_finrank_of_injective (f := post) hi
  rw [OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank,
    OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank]
  exact_mod_cast hd

/-- Occurrence in the actual restriction, followed by the retained natural
projector map, bounds every projected multiplicity on the SAME space. -/
theorem projected_coefficient_le
    {G D : Type} [Group G] [Group D] [Finite G] [Finite D]
    (N : Subgroup G) (rho : Irr G) (chi : Irr N)
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (U : Subgroup N) (theta : Irr U) (j : D →* stabilizer U theta) (eta : Irr D) :
    OrdinaryVirtualExpansionR2.character
      ((representation chi.realization.representation U theta).comp j) eta ≤
    OrdinaryVirtualExpansionR2.character
      ((representation (rho.realization.representation.comp N.subtype) U theta).comp j) eta := by
  obtain ⟨f, hf⟩ := (Irr.liesAbove_iff_nonzero_intertwiner N.subtype chi rho).mp hchi
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  have hi : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  let p := IsotypicConstituentProjectorR4.rangeMap
    chi.realization.representation (rho.realization.representation.comp N.subtype) U theta f
  let pD : IntertwiningMap
      ((representation chi.realization.representation U theta).comp j)
      ((representation (rho.realization.representation.comp N.subtype) U theta).comp j) :=
    { toLinearMap := p.toLinearMap
      isIntertwining' d := p.isIntertwining' (j d) }
  exact coefficient_le_of_injective _ _ pD
    (IsotypicConstituentProjectorR4.rangeMap_injective
      chi.realization.representation (rho.realization.representation.comp N.subtype)
      U theta f hi) eta

/-- An assigned character and exclusion of the other actual case-B
character identify the projected character itself, and prove irreducibility.
These two pairing facts are derived from the literal incidence below. -/
theorem projected_character_of_two
    {G D : Type} [Group G] [Group D] [Finite G] [Finite D]
    (N : Subgroup G) (rho : Irr G) (chi : Irr N)
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (U : Subgroup N) (theta : Irr U) (j : D →* stabilizer U theta)
    (eta0 eta1 : Irr D)
    (hsum : Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U theta).comp j) =
        fun d => eta0 d + eta1 d)
    (hfirst : characterInnerProduct (eta0 : D → ℂ) (Representation.character
      ((representation chi.realization.representation U theta).comp j)) ≠ 0)
    (hother : characterInnerProduct (eta1 : D → ℂ) (Representation.character
      ((representation chi.realization.representation U theta).comp j)) = 0) :
    Representation.character ((representation chi.realization.representation U theta).comp j) =
      (eta0 : D → ℂ) ∧
    IsIrreducible ((representation chi.realization.representation U theta).comp j) := by
  classical
  let P := (representation chi.realization.representation U theta).comp j
  let Q := (representation (rho.realization.representation.comp N.subtype) U theta).comp j
  have hne : eta0 ≠ eta1 := by
    intro h
    exact hfirst (by simpa only [h] using hother)
  have hQ : OrdinaryVirtualExpansionR2.character Q =
      Finsupp.single eta0 1 + Finsupp.single eta1 1 := by
    apply VirtualCharacter.character_injective
    rw [OrdinaryVirtualExpansionR2.character_values, VirtualCharacter.character_add,
      VirtualCharacter.character_single, VirtualCharacter.character_single]
    simp only [Int.cast_one, one_mul]
    change Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U theta).comp j) =
        (fun d => eta0 d + eta1 d)
    exact hsum
  have hz : OrdinaryVirtualExpansionR2.character P eta1 = 0 := by
    have h := (OrdinaryVirtualExpansionR2.coefficient_pairing P eta1).trans hother
    exact_mod_cast h
  have hn : OrdinaryVirtualExpansionR2.character P eta0 ≠ 0 := by
    intro h
    apply hfirst
    rw [← OrdinaryVirtualExpansionR2.coefficient_pairing P eta0, h, Int.cast_zero]
  have hc : OrdinaryVirtualExpansionR2.character P = Finsupp.single eta0 1 := by
    ext eta
    have hp := OrdinaryVirtualExpansionR2.coefficient_nonnegative P eta
    have hb := projected_coefficient_le N rho chi hchi U theta j eta
    change OrdinaryVirtualExpansionR2.character P eta ≤
      OrdinaryVirtualExpansionR2.character Q eta at hb
    rw [hQ] at hb
    by_cases h0 : eta = eta0
    · subst eta
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne] at hb
      simp only [Finsupp.single_eq_same]
      omega
    · by_cases h1 : eta = eta1
      · subst eta
        simp only [Finsupp.single_eq_of_ne (Ne.symm hne)]
        exact hz
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h0,
          Finsupp.single_eq_of_ne h1, add_zero] at hb
        rw [Finsupp.single_eq_of_ne h0]
        exact le_antisymm hb hp
  have hchar : Representation.character P = (eta0 : D → ℂ) := by
    rw [← OrdinaryVirtualExpansionR2.character_values P, hc,
      VirtualCharacter.character_single]
    simp only [Int.cast_one, one_mul]
  refine ⟨hchar, ?_⟩
  letI : IsIrreducible eta0.realization.representation := eta0.realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq eta0.realization.representation P
  exact eta0.realization_character.trans hchar.symm

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (rho : Irr G)
  {E : Type} [Fintype E] [Nonempty E] [MulAction G E]
  (B : E → Type) [∀ e, Group (B e)] [∀ e, Finite (B e)]
  (U : E → Subgroup N) (theta : ∀ e, Irr (U e))
  (j : ∀ e, B e →* stabilizer (U e) (theta e)) (eta : ∀ e, Irr (B e))
  (htotal : ∀ e : E, characterInnerProduct (eta e : B e → ℂ)
    (Representation.character
      ((representation (rho.realization.representation.comp N.subtype) (U e) (theta e)).comp
        (j e))) = 1)
  (eU : ∀ (g : G) (e : E), U e ≃* U (g • e))
  (eB : ∀ (g : G) (e : E), B e ≃* B (g • e))
  (hU : ∀ g e (u : U e), (eU g e u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g e (b : B e), inclusion (U (g • e)) (theta (g • e)) (j (g • e) (eB g e b)) =
    (MulAut.conjNormal g) (inclusion (U e) (theta e) (j e b)))
  (htheta : ∀ g e (u : U e), theta (g • e) (eU g e u) = theta e u)
  (heta : ∀ g e (b : B e), eta (g • e) (eB g e b) = eta e b)

include htotal hU hJ htheta heta in
/-- The two actual enriched indices for one case-B base pair assign
distinct packet constituents. Reindexing their literal U/theta/D data and
the already proved incidence bijection derives each projected irreducible
character. No local pairing, exclusion, or irreducibility is an input. -/
theorem original_case_b_projected_irreducible
    (hcard : Fintype.card E = Fintype.card (OddDOriginalLiteralIncidenceR55.Packet N rho))
    {D : Type} [Group D] [Finite D]
    (U0 : Subgroup N) (theta0 : Irr U0) (j0 : D →* stabilizer U0 theta0)
    (xi : Fin 2 → Irr D) (idx : Fin 2 → E) (hidx : Function.Injective idx)
    (qU : ∀ k, U0 ≃* U (idx k)) (qB : ∀ k, D ≃* B (idx k))
    (hqU : ∀ k (u : U0), (qU k u : N) = (u : N))
    (hqJ : ∀ k (d : D), inclusion (U (idx k)) (theta (idx k)) (j (idx k) (qB k d)) =
      inclusion U0 theta0 (j0 d))
    (hqtheta : ∀ k (u : U0), theta (idx k) (qU k u) = theta0 u)
    (hqeta : ∀ k (d : D), eta (idx k) (qB k d) = xi k d)
    (hsum : Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U0 theta0).comp j0) =
        fun d => xi 0 d + xi 1 d) :
    ∃ f : E ≃ OddDOriginalLiteralIncidenceR55.Packet N rho,
      (∀ e, OddDOriginalLiteralIncidenceR55.incidence N rho B U theta j eta e (f e)) ∧
      (∀ k : Fin 2,
        Representation.character
          ((representation (f (idx k)).down.val.realization.representation U0 theta0).comp j0) =
            (xi k : D → ℂ) ∧
        IsIrreducible
          ((representation (f (idx k)).down.val.realization.representation U0 theta0).comp j0)) := by
  classical
  obtain ⟨f, hf⟩ := OddDOriginalLiteralIncidenceR55.original_incidence_bijection
    N rho B U theta j eta htotal eU eB hU hJ htheta heta hcard
  have hp (k : Fin 2) (p : OddDOriginalLiteralIncidenceR55.Packet N rho) :=
    OddDOriginalProjectedTransportR55.projected_pairing_transport
      U0 (U (idx k)) theta0 (theta (idx k)) (MulEquiv.refl N)
      (qU k) (qB k) j0 (j (idx k)) (hqU k) (hqJ k) (hqtheta k)
      p.down.val p.down.val (fun _ => rfl) (xi k) (eta (idx k)) (hqeta k)
  have hfirst (k : Fin 2) : characterInnerProduct (xi k : D → ℂ)
      (Representation.character
        ((representation (f (idx k)).down.val.realization.representation U0 theta0).comp j0)) ≠ 0 := by
    have h := hf (idx k)
    change characterInnerProduct (eta (idx k) : B (idx k) → ℂ) _ ≠ 0 at h
    rwa [hp k (f (idx k))] at h
  have hzero (k l : Fin 2) (hkl : k ≠ l) : characterInnerProduct (xi l : D → ℂ)
      (Representation.character
        ((representation (f (idx k)).down.val.realization.representation U0 theta0).comp j0)) = 0 := by
    by_contra hn
    have hc : OddDOriginalLiteralIncidenceR55.incidence N rho B U theta j eta
        (idx l) (f (idx k)) := by
      change characterInnerProduct (eta (idx l) : B (idx l) → ℂ) _ ≠ 0
      rw [hp l (f (idx k))]
      exact hn
    obtain ⟨p, _h, hu⟩ := OddDOriginalLiteralIncidenceR55.unique_packet
      N rho B U theta j eta htotal (idx l)
    have he : f (idx k) = f (idx l) := (hu _ hc).trans (hu _ (hf (idx l))).symm
    exact hkl (hidx (f.injective he))
  refine ⟨f, hf, ?_⟩
  intro k
  have h0 := projected_character_of_two N rho (f (idx 0)).down.val
    (f (idx 0)).down.property U0 theta0 j0 (xi 0) (xi 1) hsum
    (hfirst 0) (hzero 0 1 (by decide))
  have hswap : Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U0 theta0).comp j0) =
        fun d => xi 1 d + xi 0 d := by
    simpa only [add_comm] using hsum
  have h1 := projected_character_of_two N rho (f (idx 1)).down.val
    (f (idx 1)).down.property U0 theta0 j0 (xi 1) (xi 0) hswap
    (hfirst 1) (hzero 1 0 (by decide))
  fin_cases k
  · exact h0
  · exact h1

end Feit.OddDOriginalCaseBProjectedR55
