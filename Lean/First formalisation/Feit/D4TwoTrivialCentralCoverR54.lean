import Feit.RationalS3ExtensionR11
import Feit.B3LinearOriginalRationalMatchedR48
import Feit.TypeASourceTransportR43
import Feit.ChiefFactorSource

/-! The trivial-central-character branch of the exceptional D4(2) cover.
The actual full S3 complement and projection compatibility determine the
prescribed character stabilizer. Local order-two table extensions feed the
retained rational-S3 theorem; its global extension is constructed internally.
The rational lower line and central inflation then produce the relation on
the same cover. No full stabilizer, global extension or matched pair is an
input. Actual group/table realization and the nontrivial-central branches
remain separate; this is not a new 143-character census. -/
noncomputable section
set_option Elab.async false
namespace Feit.D4TwoTrivialCentralCoverR54
open CentralInflationGeometryR11 E6LiteralNormalRestrictionR44

variable {S U : Type} [Group S] [Group U]

def graphStabilizer (phi : Equiv.Perm (Fin 3) →* MulAut S)
    (rho : OrdinaryIrreducibleCharacter S) : Subgroup (Equiv.Perm (Fin 3)) :=
  rho.automorphismStabilizer.comap phi

def restrictedAction (phi : Equiv.Perm (Fin 3) →* MulAut S)
    (rho : OrdinaryIrreducibleCharacter S) : graphStabilizer phi rho →* MulAut S :=
  phi.comp (graphStabilizer phi rho).subtype

def ambientInclusion (phi : Equiv.Perm (Fin 3) →* MulAut S)
    (rho : OrdinaryIrreducibleCharacter S) :
    (S ⋊[restrictedAction phi rho] graphStabilizer phi rho) →*
      (S ⋊[phi] Equiv.Perm (Fin 3)) where
  toFun x := ⟨x.left, x.right.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ambientInclusion_injective (phi : Equiv.Perm (Fin 3) →* MulAut S)
    (rho : OrdinaryIrreducibleCharacter S) :
    Function.Injective (ambientInclusion phi rho) := by
  intro x y h
  apply SemidirectProduct.ext
  · exact congrArg (fun z : S ⋊[phi] Equiv.Perm (Fin 3) => z.left) h
  · apply Subtype.ext
    exact congrArg (fun z : S ⋊[phi] Equiv.Perm (Fin 3) => z.right) h

variable (phi : Equiv.Perm (Fin 3) →* MulAut S)
  (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter U)
  (project : U →* S) (hproject : Function.Surjective project)
  (E : (S ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut U)
  (htrace : ∀ u, rho.character (project u) = chi.character u)
  (haction : ∀ x u, project (E x u) =
    x.left * phi x.right (project u) * x.left⁻¹)

def stabilizerHom :
    (S ⋊[restrictedAction phi rho] graphStabilizer phi rho) →*
      chi.automorphismStabilizer where
  toFun x := ⟨E (ambientInclusion phi rho x), by
    intro u
    rw [← htrace, haction, rho.character_conj]
    exact (x.right.property (project u)).trans (htrace u)⟩
  map_one' := by apply Subtype.ext; exact E.map_one
  map_mul' x y := by
    apply Subtype.ext
    exact (E.toMonoidHom.comp (ambientInclusion phi rho)).map_mul x y

include hproject in
theorem stabilizerHom_bijective :
    Function.Bijective (stabilizerHom phi rho chi project E htrace haction) := by
  constructor
  · intro x y h
    apply ambientInclusion_injective phi rho
    apply E.injective
    exact congrArg Subtype.val h
  · intro a
    let z := E.symm a.val
    have hz : z.right ∈ graphStabilizer phi rho := by
      intro s
      obtain ⟨u, rfl⟩ := hproject s
      calc
        rho.character (phi z.right (project u)) =
            rho.character (z.left * phi z.right (project u) * z.left⁻¹) :=
          (rho.character_conj _ _).symm
        _ = rho.character (project (E z u)) := congrArg rho.character (haction z u).symm
        _ = chi.character (E z u) := htrace _
        _ = chi.character u := by simpa only [z, E.apply_symm_apply] using a.property u
        _ = rho.character (project u) := (htrace u).symm
    refine ⟨⟨z.left, ⟨z.right, hz⟩⟩, ?_⟩
    apply Subtype.ext
    change E (ambientInclusion phi rho ⟨z.left, ⟨z.right, hz⟩⟩) = a.val
    exact E.apply_symm_apply a.val

def stabilizerEquiv :
    (S ⋊[restrictedAction phi rho] graphStabilizer phi rho) ≃*
      chi.automorphismStabilizer :=
  MulEquiv.ofBijective (stabilizerHom phi rho chi project E htrace haction)
    (stabilizerHom_bijective phi rho chi project hproject E htrace haction)

theorem inner_mem (u : U) : MulAut.conj u ∈ chi.automorphismStabilizer :=
  fun t => chi.character_conj t u

variable (hinner : ∀ u, E (SemidirectProduct.inl (project u)) = MulAut.conj u)

include hinner in
theorem stabilizerEquiv_inner (u : U) :
    (stabilizerEquiv phi rho chi project hproject E htrace haction).symm
      (innerMap chi.automorphismStabilizer (inner_mem chi) u) =
        SemidirectProduct.inl (project u) := by
  apply (stabilizerEquiv phi rho chi project hproject E htrace haction).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (hinner u).symm

variable [Finite S] [Nontrivial S] [Finite U]

include hproject htrace haction hinner in
theorem original_trivial_central_relation
    (hrat : rho.field = ⊥)
    (hloc : ∀ H : Subgroup (graphStabilizer phi rho), Nat.card H = 2 →
      ∃ X : Irr (S ⋊[S3SemidirectParityR11.restrictedAction (graphStabilizer phi rho)
        (restrictedAction phi rho) H] H),
        X.field = ⊥ ∧ ∀ s, X (SemidirectProduct.inl s) = rho.character s)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ P : CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  let a := restrictedAction phi rho
  let e := stabilizerEquiv phi rho chi project hproject E htrace haction
  obtain ⟨X, hXfield, hX⟩ := RationalS3ExtensionR11.exists_rational_extension
    (graphStabilizer phi rho) a (Irr.ofOrdinary rho)
    (hBrauer _) hrat (fun g s => g.property s) hloc
  let rhoTop := rho.pullbackOfEquiv (Subgroup.topEquiv : (⊤ : Subgroup S) ≃* S)
  have hXtop (s : (⊤ : Subgroup S)) : X (SemidirectProduct.inl s.val) =
      rhoTop.character s := hX s.val
  have hnormal : embedded a (⊤ : Subgroup S) =
      (SemidirectProduct.rightHom : (S ⋊[a] graphStabilizer phi rho) →*
        graphStabilizer phi rho).ker := by
    change (⊤ : Subgroup S).map SemidirectProduct.inl = _
    rw [← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom]
  letI : (embedded a (⊤ : Subgroup S)).Normal := hnormal.symm ▸ inferInstance
  have heinner (u : U) : e.symm (innerMap chi.automorphismStabilizer (inner_mem chi) u) =
      SemidirectProduct.inl (project u) :=
    stabilizerEquiv_inner phi rho chi project hproject E htrace haction hinner u
  have hS : (embedded a (⊤ : Subgroup S)).map e.toMonoidHom =
      innerSubgroup chi.automorphismStabilizer (inner_mem chi) := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, _, rfl⟩ := hx
      obtain ⟨u, hu⟩ := hproject s
      refine ⟨u, ?_⟩
      apply e.symm.injective
      rw [heinner, hu]
      exact (e.symm_apply_apply _).symm
    · rintro ⟨u, rfl⟩
      refine ⟨SemidirectProduct.inl (project u), ⟨project u, Subgroup.mem_top _, rfl⟩, ?_⟩
      exact (congrArg e (heinner u)).symm.trans (e.apply_symm_apply _)
  have hchi (u : U) : X (e.symm (innerMap chi.automorphismStabilizer (inner_mem chi) u)) =
      chi.character u := by
    rw [heinner, hX]
    exact htrace u
  exact B3LinearOriginalRationalMatchedR48.original_rational_matched
    a (⊥ : Subgroup S) (by intro o b hb; simpa only [Subgroup.mem_bot] using
      (show a o b = 1 by rw [Subgroup.mem_bot.mp hb, map_one]))
    1 (fun _ _ => rfl) (fun _ => ⟨1, by simp⟩) (⊤ : Subgroup S)
    (fun s => ⟨s, Subgroup.mem_top _, 1, Subgroup.one_mem _, mul_one s⟩)
    (by simpa only [top_inf_eq] using (bot_lt_top : (⊥ : Subgroup S) < ⊤))
    X rhoTop hXtop hXfield.le chi.automorphismStabilizer (inner_mem chi) e hS chi hchi
    (hBrauer _) (hBrauer _) (fun H => hBrauer H) (fun H => hBrauer H)

/-- This branch supplies every prescribed outer-subgroup clause on the same
actual exceptional cover, without replacing its C2 x C2 central kernel. -/
theorem prescribed_cover_clause (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (chi : OrdinaryIrreducibleCharacter cover.Carrier)
    (rho : OrdinaryIrreducibleCharacter simple.Carrier)
    (phi : Equiv.Perm (Fin 3) →* MulAut simple.Carrier)
    (E : (simple.Carrier ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut cover.Carrier)
    (htrace : ∀ u, rho.character (cover.cover.projection u) = chi.character u)
    (haction : ∀ x u, cover.cover.projection (E x u) =
      x.left * phi x.right (cover.cover.projection u) * x.left⁻¹)
    (hinner : ∀ u, E (SemidirectProduct.inl (cover.cover.projection u)) = MulAut.conj u)
    (hrat : rho.field = ⊥)
    (hloc : ∀ H : Subgroup (graphStabilizer phi rho), Nat.card H = 2 →
      ∃ X : Irr (simple.Carrier ⋊[S3SemidirectParityR11.restrictedAction
        (graphStabilizer phi rho) (restrictedAction phi rho) H] H),
        X.field = ⊥ ∧ ∀ s, X (SemidirectProduct.inl s) = rho.character s)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ chi.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier chi
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨P, _, _⟩ := original_trivial_central_relation phi rho chi
    cover.cover.projection cover.cover.surjective E htrace haction hinner hrat hloc hBrauer
  exact ⟨TypeASourceTransportR43.restrictAction P
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((chi.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.D4TwoTrivialCentralCoverR54
