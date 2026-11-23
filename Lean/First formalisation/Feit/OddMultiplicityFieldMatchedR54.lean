import Feit.SourceOddDualityReturnsR2
import Feit.OddMultiplicityFieldSourceCorrectionR54
import Feit.OddDualityVirtualSourceR2
import Feit.ProjectivePairCorrectionR2
import Feit.CorrectedProjectiveRealizationR2

/-!
# The literal odd virtual multiplicity and duality source lemma

The original invariant characters construct the two associated systems over
the concrete cyclotomic closure. A supportwise diagonal kernel constructs the
actual quotient virtual character. The actual signed multiplicity determinant
and normal duality then construct one correction, before all coefficient
automorphisms and all centralizer elements. The final finite central cover
retains the original normal group, intersection character and action image.

Only the four indicated published finite-group Brauer realizations are
external mathematical inputs. No projective system, correction, coefficient
return, scalar matching or matched-pair conclusion is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.OddMultiplicityFieldMatchedR54
open ProjectiveMatrixDuality OddDualityFiberGeometryR2 SourceOddDualitySystemsR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))
  (hcover : N ⊔ H = ⊤)
  (hχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (hβ : ∀ h : H, ∀ m : (N ⊓ H : Subgroup A),
    β (CoprimeMultiplicitySourceGeometryR2.intersectionAction N H h m) = β m)
  (hfields : χ.field ≤ β.field)
  (hC : Subgroup.centralizer (N : Set A) ≤ H) (hM : N ⊓ H < N)
  (V : VirtualCharacter (Ambient N H))
  (hV : OddDualityVirtualSourceR2.DiagonalActsTrivially N H hC V)
  (hvalues : ∀ g, VirtualCharacter.character V g ∈ β.field)
  (m : ℤ) (hm : Odd m)
  (hpair : characterInnerProduct
    (fun x : N × (N ⊓ H : Subgroup A) => VirtualCharacter.character V (normalInclusion N H x))
    (fun x => χ x.1 * star (β x.2)) = m)
  (d : MulAut (Ambient N H)) (hd : (normal N H).map d.toMonoidHom = normal N H)
  (hquot : ∀ g, projection N H (d g) = projection N H g)
  (hdiag : ∀ c, d (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) =
    VirtualDiagonalCentralizer.diagonalInclusion N H hC c)
  (hdual : ∀ n, theta N H χ β ((normalAutomorphism (normal N H) d hd).symm n) =
    star (theta N H χ β n))
  (hA : BrauerRealisationInput (UpperCover N H χ β hcover hχ hβ))
  (hB : BrauerRealisationInput (LowerCover N H χ β hcover hχ hβ))
  (hG : BrauerRealisationInput (CentralCocycleExtension.Extension (normal N H)
    (tensorFactor N H χ β hcover hχ hβ)))
  (hQ : BrauerRealisationInput (CentralCocycleExtension.Extension (normal N H)
    (tensorFactor N H χ β hcover hχ hβ) ⧸
      CentralCocycleExtension.normal (normal N H) (tensorFactor N H χ β hcover hχ hβ)))

local notation "X" => upper N H χ β hcover hχ hβ hA
local notation "Y" => lower N H χ β hcover hχ hβ hB
local notation "ιc" => coefficientInclusion N H χ β hcover hχ hβ
local notation "αX" => upperFactor N H χ β hcover hχ hβ
local notation "αY" => lowerFactor N H χ β hcover hχ hβ

include hfields hC hM hV hvalues hm hpair hd hquot hdiag hdual hA hB hG hQ in
/-- Source `red:odd-multiplicity-duality`, with exact original intersection
coordinates and original beta. The source multiplicity is an arbitrary signed
odd integer, and d need not be an involution. Virtual values lie in β.field;
only automorphisms fixing that field are used. The same constructed cover
retains its surjective central projection onto the original A. -/
theorem exists_matched_pair :
    ∃ D : CyclotomicMatchedPairRealization N χ.realization (conjugationImage N),
      ∃ f : (N ⊓ H : Subgroup A) ≃* (D.normal ⊓ D.lower : Subgroup D.ambient),
        (∀ x, D.normalEquiv ⟨(f x).val, (f x).property.1⟩ = ⟨x.val, x.property.1⟩) ∧
        (∀ x, D.pair.alpha.character (f x) = β x) ∧
        ∃ q : D.ambient →* A, Function.Surjective q ∧
          q.ker ≤ Subgroup.center D.ambient ∧
          (∀ n : D.normal, q n.val = (D.normalEquiv n).val) ∧
          D.lower = H.comap q := by
  classical
  let W := OddDualityVirtualSourceR2.quotientVirtual N H hC V hV
  have hW : ∀ g, VirtualCharacter.character W
      (VirtualDiagonalCentralizer.quotientMap N H hC g) ∈ β.field := by
    intro g
    rw [OddDualityVirtualSourceR2.quotientVirtual_character]
    exact hvalues g
  have hWp := OddDualityVirtualSourceR2.normal_pairing N H hC V χ β hV m hpair
  obtain ⟨k, hk1, hkfactor, _hkfinite, hkreturn, hkscalar⟩ :=
    OddMultiplicityFieldSourceCorrectionR54.exists_source_correction N H χ β hcover hχ hβ hA hB
      hfields hC W hW m hm hWp d hd hquot hdiag hdual hG hQ
  let P := ProjectivePairCorrectionR2.correct (QuotientGroup.mk' N) k X
  have hP1 : P 1 = 1 := ProjectivePairCorrectionR2.correct_one _ _ _ hk1
    (upper_one N H χ β hcover hχ hβ hA)
  have hPmul (a b : A) : P a * P b =
      scalar (ιc (αY (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b) :=
    ProjectivePairCorrectionR2.correct_mul _ k X (fun q r => ιc (αX q r))
      (fun q r => ιc (αY q r)) (upper_mul N H χ β hcover hχ hβ hA) hkfactor a b
  have hPN (n : N) : P n.val = X n.val :=
    ProjectivePairCorrectionR2.correct_kernel _ _ _ hk1 _
      ((QuotientGroup.eq_one_iff n.val).mpr n.property)
  have htrace {j : ℕ} {G : Type} [Group G]
      (R : Representation cyclotomicClosure G (Fin j → cyclotomicClosure)) (g : G) :
      Matrix.trace (representationMatrixOver R g : Matrix (Fin j) (Fin j) cyclotomicClosure) =
        R.character g :=
    (LinearMap.trace_eq_matrix_trace cyclotomicClosure (Pi.basisFun _ _) (R g)).symm
  have hχP (n : N) : ((Matrix.trace (P n.val).val : cyclotomicClosure) : ℂ) =
      χ.realization.character n := by
    rw [hPN, upper_normal, htrace, upper_normal_character]
    exact (congrFun χ.realization_character n).symm
  have hβY (n : (N ⊓ H : Subgroup A)) :
      ((Matrix.trace (Y ⟨n.val, n.property.2⟩).val : cyclotomicClosure) : ℂ) =
        β.realization.character n := by
    let n' : N.subgroupOf H := ⟨⟨n.val, n.property.2⟩, n.property.1⟩
    change ((Matrix.trace (Y n'.val).val : cyclotomicClosure) : ℂ) = _
    rw [lower_normal, htrace, lower_normal_character]
    exact (congrFun β.realization_character n).symm
  let e := SourceOddDualityReturnsR2.upperScalar N H χ β hcover hχ hβ hA
  let f := SourceOddDualityReturnsR2.lowerScalar N H χ β hcover hχ hβ hB hC
  have hXe (c : Subgroup.centralizer (N : Set A)) : X c.val = scalar (e c) :=
    SourceOddDualityReturnsR2.upperScalar_spec N H χ β hcover hχ hβ hA c
  have hYf (c : Subgroup.centralizer (N : Set A)) :
      Y ⟨c.val, hC c.property⟩ = scalar (f c) :=
    SourceOddDualityReturnsR2.lowerScalar_spec N H χ β hcover hχ hβ hB hC c
  have hPf (c : Subgroup.centralizer (N : Set A)) : P c.val = scalar (f c) :=
    ProjectivePairCorrectionR2.correct_scalar _ _ _ _ (e c) (f c) (hXe c)
      (hkscalar c (e c) (f c) (hXe c) (hYf c))
  have hreturn : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure β.realization.field σ →
      ∃ v : A ⧸ N → cyclotomicClosureˣ,
      ∃ U : (Matrix _ _ cyclotomicClosure)ˣ,
      ∃ T : (Matrix _ _ cyclotomicClosure)ˣ,
        (∀ a, U * coefficient σ.toRingEquiv (P a) =
          scalar (v (QuotientGroup.mk' N a)) * P a * U) ∧
        (∀ a : H, T * coefficient σ.toRingEquiv (Y a) =
          scalar (v (QuotientGroup.mk' N a.val)) * Y a * T) := by
    intro σ hσ
    rw [β.realization_field] at hσ
    obtain ⟨u, v, S, T, hu1, hv1, hXu, hYv⟩ :=
      SourceOddDualityReturnsR2.paired_returns N H χ β hcover hχ hβ hA hB hfields σ hσ
    have hPk := ProjectivePairCorrectionR2.correct_return (QuotientGroup.mk' N) k u v X
      σ.toRingEquiv S hXu (hkreturn σ hσ u v S T hu1 hv1 hXu hYv)
    refine ⟨v, S⁻¹, T⁻¹, ?_, ?_⟩
    · intro a
      rw [hPk, MulAut.conj_apply]
      rw [← mul_assoc, ← (scalar_commute (v (QuotientGroup.mk' N a)) S⁻¹).eq, mul_assoc]
      simp only [P, mul_assoc, inv_mul_cancel_left]
    · intro a
      rw [hYv, MulAut.conj_apply]
      rw [← mul_assoc, ← (scalar_commute (v (QuotientGroup.mk' N a.val)) T⁻¹).eq, mul_assoc]
      simp only [mul_assoc, inv_mul_cancel_left]
  let D := CorrectedProjectiveMatchedPairR2.realization N αY ιc H P Y hP1 (lower_one N H χ β hcover hχ hβ hB)
      hPmul (lower_mul N H χ β hcover hχ hβ hB) hcover hC hM
      χ.realization β.realization hχP hβY f hPf hYf hreturn
  refine ⟨D, (CocycleCoverGeometryR2.originalIntersectionEquiv N αY H).symm,
    ?_, ?_, CentralCocycleExtension.projection N αY,
    CentralCocycleExtension.projection_surjective N αY,
    CentralCocycleExtension.projection_kernel_central N αY, ?_, rfl⟩
  · exact CorrectedProjectiveMatchedPairR2.original_normal_coordinates N αY ιc H P Y hP1 (lower_one N H χ β hcover hχ hβ hB)
      hPmul (lower_mul N H χ β hcover hχ hβ hB) hcover hC hM
      χ.realization β.realization hχP hβY f hPf hYf hreturn
  · intro x
    exact (CorrectedProjectiveMatchedPairR2.original_lower_character
      N αY ιc H P Y hP1 (lower_one N H χ β hcover hχ hβ hB)
      hPmul (lower_mul N H χ β hcover hχ hβ hB) hcover hC hM
      χ.realization β.realization hχP hβY f hPf hYf hreturn x).trans (congrFun β.realization_character x)
  · intro n
    exact (CentralCocycleExtension.normalEquiv_symm_base N αY n).symm

end Feit.OddMultiplicityFieldMatchedR54

