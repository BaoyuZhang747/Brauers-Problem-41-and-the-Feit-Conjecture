import Feit.SkewLeviSignedVirtualR8
import Feit.VirtualProjectiveTheorem

/-! The actual signed compact-support contraction supplies the literal product
pairing and integer-valued virtual character required by the existing finite
common-cover theorem. The geometric contraction is still an explicit premise.
No selected multiplicity, cocycle, extension or matched conclusion is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SkewLeviSignedVirtualProjectiveR9
open ClassicalCompactSupportInterfaceR8 CentralCocycleExtension
variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
  (hC : VirtualDiagonalCentralizer.centralizer N ≤ H)
  (action : OddDualityFiberGeometryR2.Ambient N H →* CategoryTheory.Aut X.obj)
  (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
    action (VirtualDiagonalCentralizer.diagonalInclusion N H hC c)=1)
  (s : ℕ) (χ : Irr N) (θ : Irr (N.subgroupOf H))

local notation "SV" => SkewLeviSignedVirtualR8.signedVirtual C X ell N H hC action hdiag s

/-- This is the exact product-coordinate pairing consumed by the finite
common-cover theorem; the inverse-right contraction convention is unchanged. -/
theorem product_pairing_one
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action
        (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (θ : _ → ℂ)=
      fun n => (-1:ℂ)^s*χ n) :
    characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) SV)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => χ x.1*star (θ x.2))=1 := by
  letI : Fintype (N × N.subgroupOf H) := Fintype.ofFinite _
  rw [characterInnerProduct_comm]
  simp only [VirtualCharacter.character_inflate,SkewLeviSignedVirtualR8.signed_values,
    SkewLeviCompactSupportR8.quotient_values]
  rw [characterInnerProduct_const_mul_right]
  have hc : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action
        (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (θ : _ → ℂ)=
      fun n => (((-1:ℤ)^s:ℤ):ℂ)*χ n := by simpa using hcontract
  rw [←FiniteBimoduleContractionR8.pairing_conjugate,hc,
    ←VirtualCharacter.character_single,VirtualCharacter.coefficient_eq_pairing]
  simp only [Finsupp.single_eq_same,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [←mul_pow]
  norm_num

include hdiag in
/-- The common finite central cover is constructed by the existing theorem.
All original invariance, properness and field hypotheses remain visible. -/
theorem exists_finite_central_cover [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n)=χ n)
    (hinv₀ : ∀ h : H, ∀ m : N.subgroupOf H,
      θ (conjugationAction (N.subgroupOf H) h m)=θ m)
    (hfields : χ.field ≤ θ.field)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action
        (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (θ : _ → ℂ)=
      fun n => (-1:ℂ)^s*χ n)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (A ⧸ N) Z,
        Function.Surjective (projection N α) ∧
        Function.Injective (normalInclusion N α) ∧
        (∀ n : N, projection N α (normalInclusion N α n) = (n : A)) ∧
        lower N α H = H.comap (projection N α) ∧
        normal N α ⊔ lower N α H = ⊤ ∧
        normal N α ⊓ lower N α H = (H.subgroupOf N).map (normalInclusion N α) ∧
        normal N α ⊓ lower N α H < normal N α ∧
        (projection N α).ker ≤ Subgroup.center (Extension N α) ∧
        Subgroup.centralizer (normal N α : Set (Extension N α)) =
          (Subgroup.centralizer (N : Set A)).comap (projection N α) ∧
        Subgroup.centralizer (normal N α : Set (Extension N α)) ≤ lower N α H ∧
        ∃ X : Irr (Extension N α), ∃ Y : Irr (lower N α H),
          (∀ n : N, X (normalInclusion N α n) = χ n) ∧
          (∀ m : N.subgroupOf H, Y (lowerNormalInclusion N α H m) = θ m) ∧
          (∀ c : Subgroup.centralizer (normal N α : Set (Extension N α)),
            X c.val / X 1 =
              Y ⟨c.val, centralizer_normal_le_lower N α H hC c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure θ.field σ →
            ∃ a : (Extension N α ⧸ normal N α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (Extension N α)) σ X =
                X.twist (a.comp (QuotientGroup.mk' (normal N α))) ∧
              Irr.galoisConjugate (hBrauer (lower N α H)) σ Y =
                Y.twist (a.comp ((QuotientGroup.mk' (normal N α)).comp (lower N α H).subtype))) := by
  exact VirtualProjective.exists_finite_central_cover N H hcover hC hproper χ θ
    hinv hinv₀ hfields SV
    (SkewLeviSignedVirtualR8.signed_field C X ell N H hC action hdiag s hp hInt θ.field.toSubfield)
    (product_pairing_one C X ell N H hC action hdiag s χ θ hcontract) hBrauer

end Feit.SkewLeviSignedVirtualProjectiveR9
