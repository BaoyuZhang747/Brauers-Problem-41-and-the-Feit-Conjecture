import Feit.OrdinarySelectedPacketR6
import Feit.OrdinaryCyclotomicPacketsR6
import Feit.UniqueSelectedIrrR2
import Feit.OrdinaryPacketStabilizerR6
import Feit.CyclotomicPacketFixedFieldR6

/-! Coefficient fixedness and individual field bounds for the unique actual
constituent selected by a literal total restriction multiplicity of one.
Packet invariance is supplied only at this generic auxiliary boundary; the
source consumer must use the proved canonical packet criterion. The total
multiplicity-one premise remains an open source obligation. No individual
coefficient invariance, uniqueness, or target-field bound is assumed. -/

noncomputable section
namespace Feit.OrdinarySelectedCyclotomicR6
open OrdinarySelectedPacketR6 OrdinaryCyclotomicPacketsR6 OrdinaryPacketStabilizerR6

variable {G N U : Type} [Group G] [Group N] [Group U]
  [Finite G] [Finite N] [Finite U]
  (i : N →* G) (j : U →* N) (rho : Irr G) (eta : Irr U)
  (htotal : characterInnerProduct (eta : U → ℂ) ((rho : G → ℂ) ∘ i ∘ j) = 1)
  (chi : Irr N) (hchi : Irr.LiesAbove i chi rho) (heta : Irr.LiesAbove j eta chi)
  (hN : BrauerRealisationInput N)

include htotal hchi heta in
theorem selected_galois_fixed (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hpacket : Irr.galoisConjugate hN σ '' {xi : Irr N | Irr.LiesAbove i xi rho} =
      {xi : Irr N | Irr.LiesAbove i xi rho})
    (hetafix : ∀ u, σ (eta.closureValue u) = eta.closureValue u) :
    Irr.galoisConjugate hN σ chi = chi := by
  have hmem : Irr.LiesAbove i (Irr.galoisConjugate hN σ chi) rho := by
    change Irr.galoisConjugate hN σ chi ∈ {xi : Irr N | Irr.LiesAbove i xi rho}
    rw [← hpacket]
    exact ⟨chi, hchi, rfl⟩
  have hetac : Irr.LiesAbove j eta (Irr.galoisConjugate hN σ chi) :=
    (liesAbove_iff_of_values j σ eta eta chi (Irr.galoisConjugate hN σ chi)
      (fun u => by rw [hetafix, Irr.closureValue_coe])
      (Irr.galoisConjugate_apply hN σ chi)).mpr heta
  exact selected_unique i j rho eta htotal chi _ hchi heta hmem hetac

include htotal hchi heta in
theorem selected_field_le (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hetaK : eta.field ≤ K)
    (hpacket : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      Irr.galoisConjugate hN σ.val '' {xi : Irr N | Irr.LiesAbove i xi rho} =
        {xi : Irr N | Irr.LiesAbove i xi rho}) : chi.field ≤ K := by
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hN chi K hK).mpr
  intro σ
  apply selected_galois_fixed i j rho eta htotal chi hchi heta hN σ.val (hpacket σ)
  intro u
  apply (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property
  apply (IntermediateField.mem_restrict hK _).mpr
  rw [Irr.closureValue_coe]
  exact hetaK (mem_characterField (eta : U → ℂ) u)

include htotal hchi heta in
/-- A computed packet exponent criterion supplies the packet stability needed
for the individual field bound. This does not identify the packet with chi. -/
theorem selected_field_le_of_exponent_criterion
    (w : cyclotomicClosure) (M : ℕ) (hM : 0 < M) (hw : w ^ M = 1)
    (r : ℕ) (hr : 0 < r)
    (criterion : ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ),
      σ w = w ^ u →
        (Irr.galoisConjugate hN σ '' {xi : Irr N | Irr.LiesAbove i xi rho} =
          {xi : Irr N | Irr.LiesAbove i xi rho} ↔ (r : ℤ) ∣ (u : ℤ) - 1))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hetaK : eta.field ≤ K)
    (hrK : cyclotomicField r ≤ K) : chi.field ≤ K := by
  apply selected_field_le i j rho eta htotal chi hchi heta hN K hK hetaK
  intro σ
  let S := packetStabilizer hN {xi : Irr N | Irr.LiesAbove i xi rho}
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ cyclotomicClosure
    (Set.mem_univ r) hr.ne'
  have hs : S = (IntermediateField.adjoin ℚ {ζ}).fixingSubgroup :=
    CyclotomicPacketFixedFieldR6.eq_fixingSubgroup_of_exponent_criterion
      S w M hM hw r hr criterion ζ hζ
  have hz : (ζ : ℂ) ∈ cyclotomicField r := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot hr
      (hζ.map_of_injective (f := cyclotomicClosure.val) Subtype.val_injective)]
    exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have hzfix : σ.val ζ = ζ :=
    (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property ζ
      ((IntermediateField.mem_restrict hK ζ).mpr (hrK hz))
  change σ.val ∈ S
  rw [hs]
  apply (IntermediateField.mem_fixingSubgroup_iff (IntermediateField.adjoin ℚ {ζ}) σ.val).mpr
  change ∀ x ∈ IntermediateField.adjoin ℚ {ζ}, σ.val • x = x
  exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
      (F := ℚ) (E := cyclotomicClosure) (S := {ζ})
      (M := cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) σ.val).mpr
        (by
          intro x hx
          have hxe : x = ζ := Set.mem_singleton_iff.mp hx
          subst x
          change σ.val ζ = ζ
          exact hzfix)

end Feit.OrdinarySelectedCyclotomicR6
