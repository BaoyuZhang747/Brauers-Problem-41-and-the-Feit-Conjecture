import Feit.CyclotomicMatchedRealization

/-!
# The prescribed outer-subgroup step in the type-A source condition

This is the original restriction step used by cases A0/A1/A2/A4 of the
current type-A application.  A full character-stabilizer realization is
restricted to the exact preimage of the prescribed outer subgroup.  Its
original character, upper and lower representations, and simultaneous
coefficient-return data are retained through the existing concrete
restriction construction.

Cases A3/A5/A6/A7 supply a prescribed-subgroup witness directly; this file
does not strengthen those exceptional cases to a full-stabilizer theorem.
No type-A family theorem or source-condition witness is an axiom here.
-/

noncomputable section
namespace Feit.TypeASourceTransportR43

universe u
variable {T U : Type u} [Group T] [Group U]
  {rho : OrdinaryIrreducibleCharacter T} {C : Subgroup (MulAut T)}

/-- Transport an existing realization along the actual normal-group
isomorphism and trace identification.  All coefficient matrices remain the
same.  The exact action-image identification is an explicit equality. -/
def onEquiv (P : CyclotomicMatchedPairRealization T rho C)
    (psi : OrdinaryIrreducibleCharacter U) (e : T ≃* U)
    (htrace : ∀ t, rho.character t = psi.character (e t))
    (D : Subgroup (MulAut U))
    (haction : C.map (MulAut.congr e).toMonoidHom = D) :
    CyclotomicMatchedPairRealization U psi D :=
  P.pair.realizationOfUpperTrace psi D (P.normalEquiv.trans e)
    (fun n => (P.upper_affords_prescribed n).trans (htrace (P.normalEquiv n)))
    (by
      calc
        P.actionGroup.map (MulAut.congr (P.normalEquiv.trans e)).toMonoidHom =
            (P.actionGroup.map (MulAut.congr P.normalEquiv).toMonoidHom).map
              (MulAut.congr e).toMonoidHom := by
          rw [Subgroup.map_map]
          congr 1
        _ = D := by rw [P.action_image, haction])

@[simp] theorem onEquiv_upper (P : CyclotomicMatchedPairRealization T rho C)
    (psi : OrdinaryIrreducibleCharacter U) (e : T ≃* U)
    (htrace : ∀ t, rho.character t = psi.character (e t))
    (D : Subgroup (MulAut U))
    (haction : C.map (MulAut.congr e).toMonoidHom = D) :
    (onEquiv P psi e htrace D haction).pair.upper = P.pair.upper := rfl

@[simp] theorem onEquiv_lower (P : CyclotomicMatchedPairRealization T rho C)
    (psi : OrdinaryIrreducibleCharacter U) (e : T ≃* U)
    (htrace : ∀ t, rho.character t = psi.character (e t))
    (D : Subgroup (MulAut U))
    (haction : C.map (MulAut.congr e).toMonoidHom = D) :
    (onEquiv P psi e htrace D haction).pair.lower = P.pair.lower := rfl

/-- The transported action of a normal element is its actual inner
automorphism of the prescribed abstract group. -/
theorem action_normal (P : CyclotomicMatchedPairRealization T rho C)
    (n : P.normal) : P.action (n : P.ambient) = MulAut.conj (P.normalEquiv n) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨m, rfl⟩ := P.normalEquiv.surjective t
  rw [P.action_on_normal]
  change P.normalEquiv ((P.pair.action (n : P.ambient) : MulAut P.normal) m) =
    P.normalEquiv n * P.normalEquiv m * (P.normalEquiv n)⁻¹
  calc
    P.normalEquiv ((P.pair.action (n : P.ambient) : MulAut P.normal) m) =
        P.normalEquiv (n * m * n⁻¹) := by
      congr 1
      apply Subtype.ext
      exact P.pair.action_conjugation (n : P.ambient) m
    _ = _ := by simp

/-- The actual ambient subgroup corresponding to the prescribed action
subgroup.  It contains the original normal subgroup, not a new copy. -/
theorem normal_le_preimage (P : CyclotomicMatchedPairRealization T rho C)
    (D : Subgroup (MulAut T))
    (hinner : ∀ t : T, MulAut.conj t ∈ D) :
    P.normal ≤ D.comap P.action := by
  intro n hn
  change P.action n ∈ D
  rw [action_normal P ⟨n, hn⟩]
  exact hinner (P.normalEquiv ⟨n, hn⟩)

/-- Restrict to the full action preimage and identify its image exactly
with D.  Surjectivity comes from the already constructed realization. -/
theorem preimage_action_image (P : CyclotomicMatchedPairRealization T rho C)
    (D : Subgroup (MulAut T)) (hDC : D ≤ C) :
    (((P.pair.action.comp (D.comap P.action).subtype).range.map
        P.actionGroup.subtype).map (MulAut.congr P.normalEquiv).toMonoidHom) = D := by
  ext a
  constructor
  · rintro ⟨b, ⟨c, ⟨x, rfl⟩, rfl⟩, rfl⟩
    exact x.property
  · intro ha
    have haC : a ∈ P.action.range := by rw [P.action_range]; exact hDC ha
    obtain ⟨x, hx⟩ := haC
    refine ⟨(P.pair.action x : MulAut P.normal), ?_, hx⟩
    refine ⟨P.pair.action x, ?_, rfl⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    change P.action x ∈ D
    rw [hx]
    exact ha

/-- The original realization restricted to D, with the same prescribed
character and the exact full preimage ambient group. -/
def restrictAction (P : CyclotomicMatchedPairRealization T rho C)
    (D : Subgroup (MulAut T)) (hDC : D ≤ C)
    (hinner : ∀ t : T, MulAut.conj t ∈ D) :
    CyclotomicMatchedPairRealization T rho D :=
  onEquiv
    (P.pair.restrictionRealization (D.comap P.action) (normal_le_preimage P D hinner))
    rho P.normalEquiv (fun _ => rfl) D (preimage_action_image P D hDC)

@[simp] theorem restrictAction_upper (P : CyclotomicMatchedPairRealization T rho C)
    (D : Subgroup (MulAut T)) (hDC : D ≤ C)
    (hinner : ∀ t : T, MulAut.conj t ∈ D) :
    (restrictAction P D hDC hinner).pair.upper =
      P.pair.upper.comp (D.comap P.action).subtype := rfl

@[simp] theorem restrictAction_lower (P : CyclotomicMatchedPairRealization T rho C)
    (D : Subgroup (MulAut T)) (hDC : D ≤ C)
    (hinner : ∀ t : T, MulAut.conj t ∈ D) :
    (restrictAction P D hDC hinner).pair.lower =
      P.pair.lower.comp (restrictedLowerInclusion P.lower (D.comap P.action)) := rfl

/-- All inner automorphisms lie in every full preimage from the actual
outer quotient.  No condition on the outer subgroup is needed here. -/
theorem inner_mem_outer_preimage
    (B : Subgroup (MulAut T ⧸ innerAutomorphisms T)) (t : T) :
    MulAut.conj t ∈ B.comap (outerAutomorphismMap T) := by
  change QuotientGroup.mk' (innerAutomorphisms T) (MulAut.conj t) ∈ B
  have h : QuotientGroup.mk' (innerAutomorphisms T) (MulAut.conj t) = 1 :=
    (QuotientGroup.eq_one_iff (MulAut.conj t)).mpr ⟨t, rfl⟩
  rw [h]
  exact B.one_mem

/-- The precise full-stabilizer-to-prescribed-B implication used by the
nonexceptional type-A branches.  It constructs every required witness by
restriction; the nilpotent subgroup and original character are prescribed. -/
theorem sourceCondition_of_fullStabilizer
    (hfull : ∀ rho : OrdinaryIrreducibleCharacter T,
      Nonempty (CyclotomicMatchedPairRealization T rho rho.automorphismStabilizer)) :
    CyclotomicSourceCondition T := by
  intro rho B _hnil hB
  obtain ⟨P⟩ := hfull rho
  exact ⟨restrictAction P (B.comap (outerAutomorphismMap T))
    ((rho.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (inner_mem_outer_preimage B)⟩

/-- Conjugating the actual automorphisms transports the stabilizer of the
same trace character exactly; character degree or field equality alone is
not used. -/
theorem stabilizer_map_of_trace
    (psi : OrdinaryIrreducibleCharacter U) (e : T ≃* U)
    (htrace : ∀ t, rho.character t = psi.character (e t)) :
    rho.automorphismStabilizer.map (MulAut.congr e).toMonoidHom =
      psi.automorphismStabilizer := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    intro u
    obtain ⟨t, rfl⟩ := e.surjective u
    change psi.character (e (a (e.symm (e t)))) = psi.character (e t)
    rw [e.symm_apply_apply, ← htrace, ← htrace]
    exact ha t
  · intro hb
    refine ⟨(MulAut.congr e).symm b, ?_, (MulAut.congr e).apply_symm_apply b⟩
    intro t
    change rho.character (e.symm (b (e t))) = rho.character t
    rw [htrace, e.apply_symm_apply, htrace]
    exact hb (e t)

/-- A full-stabilizer theorem on a selected concrete cover gives the
corresponding theorem for the prescribed isomorphic cover.  The prescribed
character is first pulled to the concrete model and the entire selected
realization is transported back. -/
theorem fullStabilizer_of_equiv (e : T ≃* U)
    (hfull : ∀ rho : OrdinaryIrreducibleCharacter T,
      Nonempty (CyclotomicMatchedPairRealization T rho rho.automorphismStabilizer)) :
    ∀ psi : OrdinaryIrreducibleCharacter U,
      Nonempty (CyclotomicMatchedPairRealization U psi psi.automorphismStabilizer) := by
  intro psi
  obtain ⟨P⟩ := hfull (psi.pullbackOfEquiv e)
  exact ⟨onEquiv P psi e (fun _ => rfl) psi.automorphismStabilizer
    (stabilizer_map_of_trace psi e (fun _ => rfl))⟩

/-- The combined cover-identification and prescribed-B application used
in the nonexceptional type-A routes.  Existence of the concrete family
endpoint is not asserted by this transport theorem. -/
theorem sourceCondition_of_equiv_fullStabilizer (e : T ≃* U)
    (hfull : ∀ rho : OrdinaryIrreducibleCharacter T,
      Nonempty (CyclotomicMatchedPairRealization T rho rho.automorphismStabilizer)) :
    CyclotomicSourceCondition U :=
  sourceCondition_of_fullStabilizer (fullStabilizer_of_equiv e hfull)

end Feit.TypeASourceTransportR43
