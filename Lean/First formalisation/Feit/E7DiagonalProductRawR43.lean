import Feit.E7DiagonalRawCarrierR43

/-! The original diagonal product relations now construct every RawCarrier
field needed by the same-pair theorem. No beta, alpha, normalization,
intersection, properness, cover or exact lower-field conclusion is input.
The remaining actual E7 obligations are the literal L/T embeddings, disjoint
commuting product, torus field action, Lang power and original kappa line. -/

noncomputable section
open scoped IsMulCommutative
namespace Feit.E7DiagonalProductRawR43
open CyclicNormCarrier E7DiagonalSamePairR43

variable {A : Type} [Group A] [Finite A]

theorem generates (D : Subgroup A) [D.Normal] (phi h : A)
    (hgen : ∀ q : A ⧸ D, q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi))
    (hcoset : QuotientGroup.mk' D h = QuotientGroup.mk' D phi) :
    D ⊔ Subgroup.zpowers h = ⊤ := by
  have hmap : (Subgroup.zpowers h).map (QuotientGroup.mk' D) = ⊤ := by
    rw [MonoidHom.map_zpowers, hcoset]
    exact top_unique (fun q _ => hgen q)
  have hc := Subgroup.comap_map_eq (QuotientGroup.mk' D) (Subgroup.zpowers h)
  rw [hmap, Subgroup.comap_top, QuotientGroup.ker_mk'] at hc
  simpa only [sup_comm] using hc.symm

theorem exists_raw (S D L T : Subgroup A) [D.Normal]
    [IsMulCommutative L] [IsMulCommutative T]
    (hSD : S ≤ D) (hLS : L ≤ S) (hTD : T ≤ D) (hST : S ⊔ T = D)
    (hnonabelian : ¬ IsMulCommutative S)
    (hc : ∀ l : L, ∀ t : T, Commute (l : A) (t : A)) (hd : Disjoint L T)
    (kappa : L →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hkappa : characterField (fun l => (kappa l : ℂ)) = K)
    (phi h : A)
    (hgen : ∀ q : A ⧸ D, q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi))
    (hcoset : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (hfix : ∀ l : L, h * (l : A) * h⁻¹ = l)
    (field : MulAut T) (hfield : ∀ t : T, (field t : A) = h * (t : A) * h⁻¹)
    (hpL : h ^ period D h ∈ L) (t : cyclotomicClosureˣ)
    (hpValue : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period D h =
      kappa ⟨h ^ period D h, hpL⟩) : Nonempty (RawCarrier S D phi K t) := by
  let B := L ⊔ T
  let e := FixedCoverCarrierLineR36.productEquiv L T hc hd
  letI : IsMulCommutative B := IsMulCommutative.of_comm (by
    intro b c
    obtain ⟨v, rfl⟩ := e.surjective b
    obtain ⟨w, rfl⟩ := e.surjective c
    rw [← map_mul, ← map_mul, mul_comm v w])
  obtain ⟨beta, hbetaField, hbetaL, _hbetaT, hnorm, hbetaInv⟩ :=
    E7DiagonalProductCarrierR43.exists_product_line L T hc hd kappa h hfix field hfield
  have hBD : B ≤ D := sup_le (hLS.trans hSD) hTD
  have hSB : S ⊔ B = D := by
    change S ⊔ (L ⊔ T) = D
    rw [← sup_assoc, sup_of_le_left hLS, hST]
  have hpB : h ^ period D h ∈ B := (show L ≤ B from le_sup_left) hpL
  have hpBeta : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period D h =
      beta ⟨h ^ period D h, hpB⟩ :=
    hpValue.trans (hbetaL ⟨h ^ period D h, hpL⟩).symm
  exact ⟨E7DiagonalRawCarrierR43.of_normalized_relations S D B L hSD hBD hLS le_sup_left
    hnonabelian hSB phi h hcoset (generates D phi h hgen hcoset) hnorm hpB beta kappa
    hbetaL hbetaInv K (hbetaField.trans hkappa).le hkappa t hpBeta⟩

end Feit.E7DiagonalProductRawR43
