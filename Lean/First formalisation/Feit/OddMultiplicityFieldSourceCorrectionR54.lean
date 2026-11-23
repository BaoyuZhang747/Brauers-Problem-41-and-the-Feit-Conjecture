import Feit.SourceOddDualitySystemsR2
import Feit.OddDualityTensorReturnsR2
import Feit.OddMultiplicityFieldCorrectionR54

/-! One correction on the original source quotient. The tensor, its normal
character, factor, coefficient returns and scalar ratios are actual constructed
objects. The inverse-pullback source convention is converted exactly, without
an involutivity hypothesis on the duality automorphism. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.OddMultiplicityFieldSourceCorrectionR54
open ProjectiveMatrixDuality ProjectiveCochains OddDualityFiberGeometryR2
open SourceOddDualitySystemsR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))
  (hcover : N ⊔ H = ⊤)
  (hχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (hβ : ∀ h : H, ∀ n : (N ⊓ H : Subgroup A),
    β (CoprimeMultiplicitySourceGeometryR2.intersectionAction N H h n) = β n)
  (hA : BrauerRealisationInput (UpperCover N H χ β hcover hχ hβ))
  (hB : BrauerRealisationInput (LowerCover N H χ β hcover hχ hβ))
  (hfields : χ.field ≤ β.field)
  (hC : Subgroup.centralizer (N : Set A) ≤ H)
  (W : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
  (hW : ∀ g : Ambient N H,
    VirtualCharacter.character W (VirtualDiagonalCentralizer.quotientMap N H hC g) ∈ β.field)
  (m : ℤ) (hm : Odd m)
  (hpair : characterInnerProduct (theta N H χ β)
    (fun n : normal N H => VirtualCharacter.character W
      (VirtualDiagonalCentralizer.quotientMap N H hC n.val)) = m)
  (d : MulAut (Ambient N H)) (hd : (normal N H).map d.toMonoidHom = normal N H)
  (hquot : ∀ g, projection N H (d g) = projection N H g)
  (hdiag : ∀ c, d (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) =
    VirtualDiagonalCentralizer.diagonalInclusion N H hC c)
  (hdualInv : ∀ n, theta N H χ β ((normalAutomorphism (normal N H) d hd).symm n) =
    star (theta N H χ β n))
  (hG : BrauerRealisationInput (CentralCocycleExtension.Extension (normal N H)
    (tensorFactor N H χ β hcover hχ hβ)))
  (hQ : BrauerRealisationInput (CentralCocycleExtension.Extension (normal N H)
    (tensorFactor N H χ β hcover hχ hβ) ⧸
      CentralCocycleExtension.normal (normal N H) (tensorFactor N H χ β hcover hχ hβ)))

local notation "X" => upper N H χ β hcover hχ hβ hA
local notation "Y" => lower N H χ β hcover hχ hβ hB
local notation "αu" => upperFactor N H χ β hcover hχ hβ
local notation "αl" => lowerFactor N H χ β hcover hχ hβ
local notation "ιc" => coefficientInclusion N H χ β hcover hχ hβ
local notation "P" => SourceOddDualitySystemsR2.tensor N H χ β hcover hχ hβ hA hB
local notation "ρ" => SourceOddDualitySystemsR2.normalRepresentation N H χ β hcover hχ hβ hA hB
local notation "α" => tensorFactor N H χ β hcover hχ hβ
local notation "eQ" => quotientEquiv N H hcover
local notation "p1" => upper_one N H χ β hcover hχ hβ hA
local notation "q1" => lower_one N H χ β hcover hχ hβ hB
local notation "pmul" => upper_mul N H χ β hcover hχ hβ hA
local notation "qmul" => lower_mul N H χ β hcover hχ hβ hB

include hfields hW hm hpair hd hquot hdiag hdualInv hG hQ in
theorem exists_source_correction :
    ∃ k : A ⧸ N → cyclotomicClosureˣ,
      k 1 = 1 ∧
      (∀ q t, coboundary k q t = (ιc (αu q t) / ιc (αl q t))⁻¹) ∧
      (∀ q, IsOfFinOrder (k q)) ∧
      (∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (_hσ : FixesFieldInCyclotomicClosure β.field σ)
        (u v : A ⧸ N → cyclotomicClosureˣ)
        (S : (Matrix _ _ cyclotomicClosure)ˣ)
        (T : (Matrix _ _ cyclotomicClosure)ˣ), u 1 = 1 → v 1 = 1 →
        (∀ a, coefficient σ.toRingEquiv (X a) =
          scalar (u (QuotientGroup.mk' N a)) * MulAut.conj S (X a)) →
        (∀ a : H, coefficient σ.toRingEquiv (Y a) =
          scalar (v (QuotientGroup.mk' N a.val)) * MulAut.conj T (Y a)) →
        ∀ q, unitAction σ.toRingEquiv (k q) / k q = (u q / v q)⁻¹) ∧
      (∀ (c : Subgroup.centralizer (N : Set A)) (e f : cyclotomicClosureˣ),
        X c.val = scalar e → Y ⟨c.val, hC c.property⟩ = scalar f →
        k (QuotientGroup.mk' N c.val) = (e / f)⁻¹) := by
  classical
  let : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩
  let : Nonempty (Fin (lowerOrdinary N H β).dimension) :=
    ⟨⟨0, (lowerOrdinary N H β).degree_pos⟩⟩
  let : Nonempty (Fin ((Module.finrank ℂ (Fin χ.realization.dimension → ℂ)) * (Module.finrank ℂ (Fin (lowerOrdinary N H β).dimension → ℂ)))) := ⟨⟨0, Nat.mul_pos Module.finrank_pos Module.finrank_pos⟩⟩
  let : Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype ρ) :=
    normal_absolutely_irreducible N H χ β hcover hχ hβ hA hB
  have hθ (n : normal N H) :
      theta N H χ β (normalAutomorphism (normal N H) d hd n) = star (theta N H χ β n) := by
    have he := congrArg star (hdualInv (normalAutomorphism (normal N H) d hd n))
    simpa only [MulEquiv.symm_apply_apply, star_star] using he.symm
  have hquot' (g : Ambient N H) :
      QuotientGroup.mk' (normal N H) (d g) = QuotientGroup.mk' (normal N H) g := by
    apply (eQ).injective
    exact hquot g
  have hpair' : characterInnerProduct
      (coordinateScalarExtension cyclotomicClosure.subtype ρ).character
      (fun n : normal N H => VirtualCharacter.character W
        (VirtualDiagonalCentralizer.quotientMap N H hC n.val)) = m := by
    have he : (coordinateScalarExtension cyclotomicClosure.subtype ρ).character =
        (theta N H χ β : normal N H → ℂ) := by
      funext n
      rw [coordinateScalarExtension_character]
      exact normal_character N H χ β hcover hχ hβ hA hB n
    rw [he]
    exact hpair
  obtain ⟨k0, hk1, hkf, hkt, hkr, _, hks⟩ :=
    OddMultiplicityFieldCorrectionR54.exists_single_correction
      (normal N H) α ιc (theta N H χ β) β.field
      (theta_field_le N H χ β hfields) ρ
      (normal_character N H χ β hcover hχ hβ hA hB) P
      (OddDualityTensorMatricesR2.tensor_one N H X Y p1 q1)
      (OddDualityTensorMatricesR2.tensor_quotient_factor N H αu αl ιc X Y pmul qmul hcover)
      (OddDualityTensorMatricesR2.tensor_normal_mul N H αu αl ιc X Y p1 q1 pmul qmul)
      (OddDualityTensorMatricesR2.tensor_covariance N H αu αl ιc X Y p1 q1 pmul qmul)
      d hd hquot' hθ (VirtualDiagonalCentralizer.quotientMap N H hC)
      (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) W hW m hm hpair' hG hQ
  refine ⟨fun q => k0 ((eQ).symm q), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_one] using hk1
  · intro q t
    have hf := hkf ((eQ).symm q) ((eQ).symm t)
    change k0 ((eQ).symm q) * k0 ((eQ).symm t) / k0 ((eQ).symm (q * t)) = _
    rw [map_mul]
    change coboundary k0 ((eQ).symm q) ((eQ).symm t) = _
    rw [hf]
    change (ιc (αu (eQ ((eQ).symm q)) (eQ ((eQ).symm t)) /
      αl (eQ ((eQ).symm q)) (eQ ((eQ).symm t))))⁻¹ = _
    rw [(eQ).apply_symm_apply, (eQ).apply_symm_apply, map_div]
  · intro q
    exact hkt ((eQ).symm q)
  · intro σ hσ u v S T hu1 hv1 hX hY q
    have hv0 : (fun z => u (eQ z) / v (eQ z)) 1 = 1 := by
      simp only [map_one, hu1, hv1, div_self']
    have hret (g : Ambient N H) : coefficient σ.toRingEquiv (P g) =
        scalar (u (eQ (QuotientGroup.mk' (normal N H) g)) /
          v (eQ (QuotientGroup.mk' (normal N H) g))) *
          MulAut.conj (OddDualityTensorReturnsR2.tensorUnit S T) (P g) :=
      OddDualityTensorReturnsR2.tensor_return N H X Y σ.toRingEquiv u v S T hX hY g
    simpa only [(eQ).apply_symm_apply] using
      hkr σ hσ (fun z => u (eQ z) / v (eQ z))
        (OddDualityTensorReturnsR2.tensorUnit S T) hv0 hret ((eQ).symm q)
  · intro c e f hXe hYf
    have hs := hks (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) (e / f)
      (VirtualDiagonalCentralizer.quotientMap_diagonal N H hC c) (hdiag c)
      (OddDualityTensorReturnsR2.tensor_scalar N H X Y
        (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) e f hXe hYf)
    have he : (eQ).symm (QuotientGroup.mk' N c.val) =
        QuotientGroup.mk' (normal N H) (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) := by
      apply (eQ).injective
      rw [(eQ).apply_symm_apply]
      rfl
    change k0 ((eQ).symm (QuotientGroup.mk' N c.val)) = _
    rw [he]
    exact hs

end Feit.OddMultiplicityFieldSourceCorrectionR54
