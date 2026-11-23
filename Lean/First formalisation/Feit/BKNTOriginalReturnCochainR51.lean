import Feit.BKNTQuotientFactorR51
import Feit.BKNTOriginalReturnFactorR51
import Feit.CoefficientMatrixSchurR2

/-! Descend the original BKNT common-return function on the actual ordinary
inertia quotient. Its normalized, normal-coset-constant complex values are
preserved exactly. The original root-valued factor supplies finite order;
there is no new normalization or extension of a Galois automorphism to C. -/
noncomputable section
namespace Feit.BKNTOriginalReturnCochainR51
open BKNT BKNTOrdinaryInertiaR51 BKNTQuotientFactorR51
open ProjectiveCochains ProjectiveMatrixDuality

variable {G : Type*} [Group G] [Finite G]
  {N : Subgroup G} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}

abbrev Quotient := (inertia N θ) ⧸ normal (N := N) (θ := θ)

def quotientCochain (μ : G → ℂˣ) (q : Quotient (N := N) (θ := θ)) : ℂˣ :=
  μ (representative normal q).val

theorem quotientCochain_apply (μ : G → ℂˣ)
    (hμ : ∀ g, Inertia N θ g → ∀ n : N, μ (g * n.val) = μ g)
    (g : inertia N θ) :
    quotientCochain μ (QuotientGroup.mk' normal g) = μ g.val := by
  let r := representative normal (QuotientGroup.mk' normal g)
  have he : QuotientGroup.mk' normal g = QuotientGroup.mk' normal r :=
    (representative_spec normal (QuotientGroup.mk' normal g)).symm
  have hn : g⁻¹ * r ∈ normal (N := N) (θ := θ) := QuotientGroup.eq.mp he
  let n : N := ⟨g.val⁻¹ * r.val, hn⟩
  have hc := hμ g.val ((mem_inertia_iff N θ g.val).mp g.property) n
  change μ r.val = μ g.val
  simpa only [n, mul_inv_cancel_left] using hc

theorem quotientCochain_one (μ : G → ℂˣ) (h1 : μ 1 = 1)
    (hμ : ∀ g, Inertia N θ g → ∀ n : N, μ (g * n.val) = μ g) :
    quotientCochain (N := N) (θ := θ) μ 1 = 1 := by
  rw [← map_one (QuotientGroup.mk' (normal (N := N) (θ := θ))),
    quotientCochain_apply μ hμ]
  exact h1

def mappedFactor (P : AssociatedProjective N θ) (φ : cyclotomicClosure →+* ℂ)
    (q r : Quotient (N := N) (θ := θ)) : ℂˣ :=
  Units.map φ.toMonoidHom (originalQuotientFactor P q r)

theorem mappedFactor_finiteOrder (P : AssociatedProjective N θ)
    (φ : cyclotomicClosure →+* ℂ) (q r : Quotient (N := N) (θ := θ)) :
    IsOfFinOrder (mappedFactor P φ q r) := by
  obtain ⟨n, hn, he⟩ := originalQuotientFactor_root P q r
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n, hn, ?_⟩
  change (Units.map φ.toMonoidHom (originalQuotientFactor P q r)) ^ n = 1
  rw [← map_pow, he, map_one]

theorem mapped_hasMatrixFactor (P : AssociatedProjective N θ)
    (φ : cyclotomicClosure →+* ℂ) :
    HasMatrixFactor
      (fun g h : inertia N θ => mappedFactor P φ
        (QuotientGroup.mk' normal g) (QuotientGroup.mk' normal h))
      (fun g : inertia N θ =>
        (mapUnits φ (P.matrix g.val) : Matrix (Fin P.degree) (Fin P.degree) ℂ)) := by
  intro g h
  have he := congrArg φ.mapMatrix (hasMatrixFactor P g h)
  simp only [map_mul, RingHom.mapMatrix_apply] at he
  rw [Matrix.map_smul' φ _ _ (map_mul φ)] at he
  simp only [mappedFactor, originalQuotientFactor_apply]
  change (P.matrix g.val : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure).map φ *
    (P.matrix h.val : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure).map φ =
      φ (P.factor g.val h.val : cyclotomicClosure) •
        (P.matrix (g * h).val : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure).map φ
  simpa only [factor] using he

theorem original_same_cyclotomic_cochain (P : AssociatedProjective N θ)
    (σ : Galois) (μ : G → ℂˣ) (h1 : μ 1 = 1)
    (hμ : ∀ g, Inertia N θ g → ∀ n : N, μ (g * n.val) = μ g)
    (T : (Matrix (Fin P.degree) (Fin P.degree) ℂ)ˣ)
    (hT : ∀ g, Inertia N θ g →
      (T : Matrix _ _ ℂ) * P.twistedMatrix 1 g σ =
        (μ g : ℂ) • P.complexMatrix g * (T : Matrix _ _ ℂ)) :
    ∃ v : Quotient (N := N) (θ := θ) → cyclotomicClosureˣ,
      v 1 = 1 ∧ ∀ g : inertia N θ,
        Units.map cyclotomicClosure.subtype.toMonoidHom
          (v (QuotientGroup.mk' normal g)) = μ g.val := by
  letI : Nonempty (Fin P.degree) := ⟨⟨0, P.positive⟩⟩
  let φ : cyclotomicClosure →+* ℂ := cyclotomicClosure.subtype
  let ψ : cyclotomicClosure →+* ℂ := φ.comp σ.toRingHom
  have hincl : algebraMap cyclotomicClosure ℂ = cyclotomicClosure.subtype := rfl
  have hσcoe : (σ.toRingEquiv.toRingHom : cyclotomicClosure → cyclotomicClosure) = σ := rfl
  obtain ⟨v, hv1, hv⟩ := BKNTOriginalReturnFactorR51.exists_same_cyclotomic_return
    (QuotientGroup.mk' normal) (QuotientGroup.mk'_surjective normal)
    (mappedFactor P φ) (mappedFactor P ψ) (quotientCochain μ)
    (quotientCochain_one μ h1 hμ)
    (mappedFactor_finiteOrder P φ) (mappedFactor_finiteOrder P ψ)
    (fun g : inertia N θ => mapUnits φ (P.matrix g.val))
    (fun g : inertia N θ => mapUnits ψ (P.matrix g.val)) T
    (mapped_hasMatrixFactor P φ) (mapped_hasMatrixFactor P ψ) (by
      intro g
      have he := hT g.val ((mem_inertia_iff N θ g.val).mp g.property)
      simpa only [quotientCochain_apply μ hμ, mapUnits_coe,
        AssociatedProjective.twistedMatrix, AssociatedProjective.complexMatrix,
        one_mul, inv_one, mul_one, Matrix.map_map, hincl, φ, ψ, RingHom.coe_comp, hσcoe] using he)
  exact ⟨v, hv1, fun g => (hv (QuotientGroup.mk' normal g)).trans
    (quotientCochain_apply μ hμ g)⟩

end Feit.BKNTOriginalReturnCochainR51

run_cmd do
  for n in [``Feit.BKNTOriginalReturnCochainR51.quotientCochain_apply,
      ``Feit.BKNTOriginalReturnCochainR51.quotientCochain_one,
      ``Feit.BKNTOriginalReturnCochainR51.mappedFactor_finiteOrder,
      ``Feit.BKNTOriginalReturnCochainR51.mapped_hasMatrixFactor,
      ``Feit.BKNTOriginalReturnCochainR51.original_same_cyclotomic_cochain] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
