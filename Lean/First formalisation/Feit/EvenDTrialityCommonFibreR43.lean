import Feit.EvenDCommonFibreInductionR43
import Feit.VirtualProjectiveTheorem

/-!
Current `red:even-d4-triality`, common-fibre part ED4-O17--O20.
The ambient group is the literal full stabilizer; no cyclicity or splitting
of its lower pair stabilizer is imposed. The two subgroup characters and
their coefficient-one geometric constructions remain inputs, while their
induction/difference and the passage to the exact diagonal quotient are
constructed. The normal constituent remains chi tensor star(theta).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDTrialityCommonFibreR43
open VirtualDiagonalCentralizer

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]

abbrev fibreNormal : Subgroup (Ambient N H) :=
  VirtualFiberProduct.normal (quotientProjection N) (subgroupProjection N H)

def normalConstituent (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (n : fibreNormal N H) : ℂ :=
  chi ((normalProductEquiv N H).symm n).1 *
    star (theta ((normalProductEquiv N H).symm n).2)

/-- Invariance is derived from the original upper and lower full actors. -/
theorem normalConstituent_invariant (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hchi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (htheta : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (d : Ambient N H) (n : fibreNormal N H) :
    normalConstituent N H chi theta (conjugationAction (fibreNormal N H) d n) =
      normalConstituent N H chi theta n := by
  change chi (conjugationAction N d.val.1 ((normalProductEquiv N H).symm n).1) *
      star (theta (conjugationAction (N.subgroupOf H) d.val.2
        ((normalProductEquiv N H).symm n).2)) = _
  rw [hchi, htheta]
  rfl

/-- The actual inclusion of the same normal product into a full preimage
subgroup. This keeps all representation and character domains fixed. -/
def intoSubgroup (D : Subgroup (Ambient N H)) (hD : fibreNormal N H ≤ D) :
    (N × N.subgroupOf H) →* D :=
  (normalProductInclusion N H).codRestrict D
    (fun x => hD (normalProductEquiv N H x).property)

@[simp] theorem intoSubgroup_coe (D : Subgroup (Ambient N H))
    (hD : fibreNormal N H ≤ D) (x : N × N.subgroupOf H) :
    (intoSubgroup N H D hD x : Ambient N H) = normalProductInclusion N H x := rfl

/-- Actual inverse images of the two quotient actors, as in ED4-O17. -/
def preimageActor (B : Subgroup (A ⧸ N)) : Subgroup (Ambient N H) :=
  B.comap (VirtualFiberProduct.projection (quotientProjection N) (subgroupProjection N H))

theorem normal_le_preimageActor (B : Subgroup (A ⧸ N)) :
    fibreNormal N H ≤ preimageActor N H B :=
  Subgroup.ker_le_comap _ B

/-- The fibre preimage index is derived from surjectivity, not assumed as
an additional character-theoretic input. -/
theorem preimageActor_index (hcover : N ⊔ H = ⊤) (B : Subgroup (A ⧸ N)) :
    (preimageActor N H B).index = B.index :=
  B.index_comap_of_surjective (VirtualFiberProduct.projection_surjective
    (quotientProjection N) (subgroupProjection N H)
    (QuotientGroup.mk'_surjective N) (subgroupProjection_surjective N H hcover))

/-- A trivial original centralizer makes the actual diagonal quotient map
an isomorphism, without replacing it by an unrelated abstract product. -/
def diagonalQuotientEquiv
    (hC : centralizer N ≤ H) (htriv : centralizer N = ⊥) :
    Ambient N H ≃* Quotient N H hC :=
  MulEquiv.ofBijective (quotientMap N H hC) ⟨by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [quotientMap_ker]
    apply le_antisymm ?_ bot_le
    rintro d ⟨c, rfl⟩
    have hc : c = 1 := by
      apply Subtype.ext
      exact (Subgroup.mem_bot).mp (htriv ▸ c.property)
    rw [hc, map_one]
    exact Subgroup.one_mem _, quotientMap_surjective N H hC⟩

/-- The exact virtual input for the projective common-cover theorem is
constructed from the two actual same-fibre geometric inputs. Neither the
index-weighted multiplicities nor the resulting coefficient one is assumed. -/
theorem exists_virtual_on_diagonal_quotient
    (hC : centralizer N ≤ H) (htriv : centralizer N = ⊥)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hchi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (htheta : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (D2 D3 : Subgroup (Ambient N H))
    (hD2 : fibreNormal N H ≤ D2) (hD3 : fibreNormal N H ≤ D3)
    (hindex2 : D2.index = 3) (hindex3 : D3.index = 2)
    (v2 : VirtualCharacter D2) (v3 : VirtualCharacter D3)
    (hvalues2 : ∀ d, VirtualCharacter.character v2 d ∈ theta.field)
    (hvalues3 : ∀ d, VirtualCharacter.character v3 d ∈ theta.field)
    (hpair2 : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character v2 (intoSubgroup N H D2 hD2 x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hpair3 : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character v3 (intoSubgroup N H D3 hD3 x))
      (fun x => chi x.1 * star (theta x.2)) = 1) :
    ∃ beta : VirtualCharacter (Quotient N H hC),
      (∀ q, VirtualCharacter.character beta q ∈ theta.field) ∧
      characterInnerProduct
        (fun x : N × N.subgroupOf H => VirtualCharacter.character
          (VirtualCharacter.inflate (quotientMap N H hC)
            (quotientMap_surjective N H hC) beta) (normalProductInclusion N H x))
        (fun x => chi x.1 * star (theta x.2)) = 1 := by
  letI : Fintype (N × N.subgroupOf H) := Fintype.ofFinite _
  have hp2 : characterInnerProduct (normalConstituent N H chi theta)
      (fun n : fibreNormal N H => VirtualCharacter.character v2 ⟨n.val, hD2 n.property⟩) = 1 := by
    rw [← VirtualFiberProduct.pairing_comp_equiv (normalProductEquiv N H)]
    simpa only [normalConstituent, MulEquiv.symm_apply_apply, intoSubgroup,
      MonoidHom.codRestrict_apply, normalProductInclusion, MonoidHom.comp_apply,
      Subgroup.subtype_apply, MulEquiv.coe_toMonoidHom] using (characterInnerProduct_comm _ _).trans hpair2
  have hp3 : characterInnerProduct (normalConstituent N H chi theta)
      (fun n : fibreNormal N H => VirtualCharacter.character v3 ⟨n.val, hD3 n.property⟩) = 1 := by
    rw [← VirtualFiberProduct.pairing_comp_equiv (normalProductEquiv N H)]
    simpa only [normalConstituent, MulEquiv.symm_apply_apply, intoSubgroup,
      MonoidHom.codRestrict_apply, normalProductInclusion, MonoidHom.comp_apply,
      Subgroup.subtype_apply, MulEquiv.coe_toMonoidHom] using (characterInnerProduct_comm _ _).trans hpair3
  obtain ⟨v, hvfield, hvpair⟩ := EvenDCommonFibreInductionR43.exists_three_sub_two
    (fibreNormal N H) D2 D3 hD2 hD3 hindex2 hindex3
    (normalConstituent N H chi theta)
    (normalConstituent_invariant N H chi theta hchi htheta)
    v2 v3 hp2 hp3 theta.field hvalues2 hvalues3
  let e := diagonalQuotientEquiv N H hC htriv
  refine ⟨VirtualFiberProduct.pullbackVirtual e.symm v, ?_, ?_⟩
  · intro q
    rw [VirtualFiberProduct.pullbackVirtual_character]
    exact hvfield _
  · have hc (x : N × N.subgroupOf H) :
        VirtualCharacter.character
          (VirtualCharacter.inflate (quotientMap N H hC)
            (quotientMap_surjective N H hC)
            (VirtualFiberProduct.pullbackVirtual e.symm v))
          (normalProductInclusion N H x) =
        VirtualCharacter.character v (normalProductInclusion N H x) := by
      rw [VirtualCharacter.character_inflate, VirtualFiberProduct.pullbackVirtual_character]
      change VirtualCharacter.character v (e.symm (e (normalProductInclusion N H x))) = _
      rw [MulEquiv.symm_apply_apply]
    simp_rw [hc]
    rw [characterInnerProduct_comm]
    have hp := VirtualFiberProduct.pairing_comp_equiv (normalProductEquiv N H)
      (normalConstituent N H chi theta)
      (fun n : fibreNormal N H => VirtualCharacter.character v n.val)
    simp only [normalConstituent, MulEquiv.symm_apply_apply] at hp
    exact hp.trans hvpair

/-- The common-cover extension pair for the remaining full-triality actor is
an output of the actual `3 - 2` construction. No complement of H, chosen
cocycle, chosen extensions, or common return line is supplied as an input. -/
theorem exists_finite_central_cover
    (hcover : N ⊔ H = ⊤) (hC : centralizer N ≤ H)
    (htriv : centralizer N = ⊥) (hproper : N ⊓ H < N)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hchi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (htheta : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (D2 D3 : Subgroup (Ambient N H))
    (hD2 : fibreNormal N H ≤ D2) (hD3 : fibreNormal N H ≤ D3)
    (hindex2 : D2.index = 3) (hindex3 : D3.index = 2)
    (v2 : VirtualCharacter D2) (v3 : VirtualCharacter D3)
    (hvalues2 : ∀ d, VirtualCharacter.character v2 d ∈ theta.field)
    (hvalues3 : ∀ d, VirtualCharacter.character v3 d ∈ theta.field)
    (hpair2 : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character v2 (intoSubgroup N H D2 hD2 x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hpair3 : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character v3 (intoSubgroup N H D3 hD3 x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ alpha : NormalizedCentralCocycle (A ⧸ N) Z,
        Function.Surjective (CentralCocycleExtension.projection N alpha) ∧
        Function.Injective (CentralCocycleExtension.normalInclusion N alpha) ∧
        (∀ n : N, CentralCocycleExtension.projection N alpha
          (CentralCocycleExtension.normalInclusion N alpha n) = (n : A)) ∧
        CentralCocycleExtension.lower N alpha H =
          H.comap (CentralCocycleExtension.projection N alpha) ∧
        CentralCocycleExtension.normal N alpha ⊔ CentralCocycleExtension.lower N alpha H = ⊤ ∧
        CentralCocycleExtension.normal N alpha ⊓ CentralCocycleExtension.lower N alpha H =
          (H.subgroupOf N).map (CentralCocycleExtension.normalInclusion N alpha) ∧
        CentralCocycleExtension.normal N alpha ⊓ CentralCocycleExtension.lower N alpha H <
          CentralCocycleExtension.normal N alpha ∧
        (CentralCocycleExtension.projection N alpha).ker ≤
          Subgroup.center (CentralCocycleExtension.Extension N alpha) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal N alpha :
            Set (CentralCocycleExtension.Extension N alpha)) =
          (centralizer N).comap (CentralCocycleExtension.projection N alpha) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal N alpha :
            Set (CentralCocycleExtension.Extension N alpha)) ≤
          CentralCocycleExtension.lower N alpha H ∧
        ∃ X : Irr (CentralCocycleExtension.Extension N alpha),
          ∃ Y : Irr (CentralCocycleExtension.lower N alpha H),
          (∀ n : N, X (CentralCocycleExtension.normalInclusion N alpha n) = chi n) ∧
          (∀ m : N.subgroupOf H,
            Y (CentralCocycleExtension.lowerNormalInclusion N alpha H m) = theta m) ∧
          (∀ c : Subgroup.centralizer (CentralCocycleExtension.normal N alpha :
              Set (CentralCocycleExtension.Extension N alpha)),
            X c.val / X 1 = Y ⟨c.val,
              CentralCocycleExtension.centralizer_normal_le_lower N alpha H hC c.property⟩ / Y 1) ∧
          (∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure theta.field sigma →
            ∃ a : (CentralCocycleExtension.Extension N alpha ⧸
                CentralCocycleExtension.normal N alpha) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.Extension N alpha)) sigma X =
                X.twist (a.comp (QuotientGroup.mk' (CentralCocycleExtension.normal N alpha))) ∧
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.lower N alpha H)) sigma Y =
                Y.twist (a.comp ((QuotientGroup.mk' (CentralCocycleExtension.normal N alpha)).comp
                  (CentralCocycleExtension.lower N alpha H).subtype))) := by
  obtain ⟨beta, hv, hp⟩ := exists_virtual_on_diagonal_quotient N H hC htriv
    chi theta hchi htheta D2 D3 hD2 hD3 hindex2 hindex3 v2 v3
    hvalues2 hvalues3 hpair2 hpair3
  exact VirtualProjective.exists_finite_central_cover N H hcover hC hproper
    chi theta hchi htheta hfields beta hv hp hBrauer

end Feit.EvenDTrialityCommonFibreR43
