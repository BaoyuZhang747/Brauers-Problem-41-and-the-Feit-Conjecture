import Feit.OddOrthogonalLowerGeometryR34

/-! Extend the same ordinary-period C4 line across the actual third torus.
The chosen extension is fixed before every coefficient automorphism. Its
full lower restriction has field Q(i), although that subgroup need not be cyclic. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalLowerExtensionR34
open Matrix CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open OddOrthogonalSpinorTorusR34 OddOrthogonalNormCoordinatesR34
open FieldPrimeCyclicTwelveMatricesR32 OddOrthogonalLowerGeometryR34
open scoped MatrixGroups

variable {k D : Type*} [Field k] [Finite k] [Group D] [Finite D]

/-- All norm and C4-line premises below are native constructed data. -/
theorem from_norm_line
    (block : GL (Fin 3) k →* D) (hblock : Function.Injective block)
    (theta : D →* SquareClasses k)
    (hspin : ∀ g, theta (block g) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
    (hnonabelian : ∃ a b : theta.ker, a * b ≠ b * a)
    (phi : MulAut D) (sigma : k ≃+* k)
    (he : ∀ M, phi (block M) = block (GeneralLinearGroup.map sigma.toRingHom M))
    (M : SL(3, k)) (hM : RotationCoordinates M)
    (hfu : phi (block (SpecialLinearGroup.toGL blockQuarter)) =
      block (SpecialLinearGroup.toGL blockQuarter))
    (hx : Commute (block (SpecialLinearGroup.toGL M))
      (block (SpecialLinearGroup.toGL blockQuarter)))
    (hWD : CyclicNormCarrier.carrier
      (lower phi (block (SpecialLinearGroup.toGL blockQuarter)))
      (word phi (block (SpecialLinearGroup.toGL M))) ⊓ normal phi =
        lower phi (block (SpecialLinearGroup.toGL blockQuarter)))
    (hDW : normal phi ⊔ CyclicNormCarrier.carrier
      (lower phi (block (SpecialLinearGroup.toGL blockQuarter)))
      (word phi (block (SpecialLinearGroup.toGL M))) = ⊤)
    (alpha : cyclotomicClosureˣ)
    (low : TrialityUnipotentC4LineR32.Data phi
      (block (SpecialLinearGroup.toGL blockQuarter))
      (block (SpecialLinearGroup.toGL M)) alpha) :
    let C := lower phi (block (SpecialLinearGroup.toGL blockQuarter))
    let W := CyclicNormCarrier.carrier C (word phi (block (SpecialLinearGroup.toGL M)))
    let T := CyclicLiftGeometryR14.lower phi (torus block)
    let N := CyclicLiftGeometryR14.lower phi theta.ker
    ∃ Y : ↥(W ⊔ T) →* ℂˣ,
      N ⊔ (W ⊔ T) = ⊤ ∧ (W ⊔ T) ⊓ N < N ∧
      (∀ t : ↥(W ⊔ T), (t : Ambient phi) ∈ T → Y t = 1) ∧
      characterField (fun l : ↥((W ⊔ T) ⊓ N) => (Y ⟨l, l.property.1⟩ : ℂ)) =
        cyclotomicField 4 ∧
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (cyclotomicField 4) tau →
        ∀ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          ell (generator phi) = CyclotomicKummerCocycle.complexRatio alpha tau →
          LinearCharacterGalois.coefficient tau Y =
            (ell.comp ((QuotientGroup.mk' (normal phi)).comp (W ⊔ T).subtype)) * Y := by
  dsimp only
  let u := block (SpecialLinearGroup.toGL (blockQuarter : SL(3, k)))
  let C := lower phi u
  let W := CyclicNormCarrier.carrier C (word phi (block (SpecialLinearGroup.toGL M)))
  let T := CyclicLiftGeometryR14.lower phi (torus block)
  let N := CyclicLiftGeometryR14.lower phi theta.ker
  obtain ⟨hCN, hCT, hn, _, hi, hsup, hab⟩ :=
    original_geometry block hblock theta hspin phi sigma he M hM hWD hDW
  have hND : N ≤ normal phi := CyclicLiftGeometryR14.lower_le_normal phi theta.ker
  have hTD : T ≤ normal phi := CyclicLiftGeometryR14.lower_le_normal phi (torus block)
  obtain ⟨Y, hYT, hYW⟩ := OddClassicalDiagonalJoinR34.exists_extension
    (normal phi) C W T hTD hWD hCT hn (carrier_abelian phi u _ hfu hx) low.Y
  refine ⟨Y, hsup, proper_lower phi theta.ker hnonabelian C W T hi hab, hYT, ?_, ?_⟩
  · calc
      characterField (fun l : ↥((W ⊔ T) ⊓ N) => (Y ⟨l, l.property.1⟩ : ℂ)) =
          characterField (fun c : C => (low.Y ⟨c, (hWD.ge c.property).1⟩ : ℂ)) :=
        OddClassicalDiagonalJoinR34.lower_field (normal phi) N C W T
          hND hTD hWD hCN hn low.Y Y hYT hYW
      _ = characterField (fun c : C => (low.beta c : ℂ)) := by
        congr 1
        funext c
        exact congrArg (fun z : ℂˣ => (z : ℂ)) (DFunLike.congr_fun low.restriction c)
      _ = cyclotomicField 4 := low.field
  · intro tau hfix ell hell
    apply OddClassicalDiagonalJoinR34.coefficient_return W T hn low.Y Y hYT hYW tau
      (ell.comp (QuotientGroup.mk' (normal phi)))
    · intro t
      change ell (QuotientGroup.mk' (normal phi) t) = 1
      have ht : (QuotientGroup.mk' (normal phi)) (t : Ambient phi) = 1 :=
        (QuotientGroup.eq_one_iff (N := normal phi) (t : Ambient phi)).mpr (hTD t.property)
      rw [ht, map_one]
    · exact low.returns tau hfix ell hell

end Feit.OddOrthogonalLowerExtensionR34
