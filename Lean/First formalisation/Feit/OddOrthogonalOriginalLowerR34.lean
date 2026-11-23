import Feit.OddOrthogonalLowerExtensionR34

/-! The original odd-B lower conclusion, with the ordinary positive-field
period f. The sign selects a native norm solution or the identity, and the
same prescribed alpha is used throughout the full torus extension. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalOriginalLowerR34
open Matrix CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open OddOrthogonalSpinorTorusR34 OddOrthogonalNormCoordinatesR34
open FieldPrimeCyclicTwelveMatricesR32 TrialityUnipotentMatricesR33
open FiniteFieldFixedMatricesR3
open scoped MatrixGroups

variable {D F k L : Type*} [Group D] [Finite D]
  [Field F] [Finite F] [Field k] [Finite k] [Field L]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- Original block, spinor and positive-Fp data suffice for the full lower line. -/
theorem original_lower
    (e : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (block : GL (Fin 3) k →* D) (hblock : Function.Injective block)
    (theta : D →* SquareClasses k)
    (hspin : ∀ g, theta (block g) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
    (hnonabelian : ∃ a b : theta.ker, a * b ≠ b * a)
    (phi : MulAut D) (hphi : orderOf phi = f)
    (he : ∀ M, phi (block M) = block
      (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    (alpha : cyclotomicClosureˣ)
    (hchoice : alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ M : SL(3, k),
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
  let iota : SL(3, k) →* D := block.comp SpecialLinearGroup.toGL
  have hiota : Function.Injective iota := hblock.comp SpecialLinearGroup.toGL_injective
  have heSL (M : SL(3, k)) : phi (iota M) =
      iota (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M) := by
    change phi (block (SpecialLinearGroup.toGL M)) = block (SpecialLinearGroup.toGL (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    rw [he]
    apply congrArg block
    apply Units.ext
    rfl
  let u := iota (blockQuarter : SL(3, k))
  have hu : orderOf u = 4 :=
    (orderOf_injective iota hiota _).trans (blockQuarter_order h2k)
  have hfu : phi u = u := by
    obtain ⟨_, hfix⟩ := original_odd iota hiota phi (qFrobeniusEquiv F k) heSL h2k
    have hquarter : u = (iota (oddMatrix : SL(3, k)))⁻¹ := by
      rw [oddMatrix_eq_inv, map_inv, inv_inv]
    rw [hquarter, map_inv, hfix]
  have hnative : ∃ M : SL(3, k), RotationCoordinates M ∧ Commute (iota M) u ∧
      CyclicNormCarrier.carrier (lower phi u) (word phi (iota M)) ⊓ normal phi = lower phi u ∧
      normal phi ⊔ CyclicNormCarrier.carrier (lower phi u) (word phi (iota M)) = ⊤ ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi u (iota M) alpha) := by
    rcases hchoice with hpos | hneg
    · subst alpha
      have hM : RotationCoordinates (1 : SL(3, k)) := by
        refine ⟨1, 0, ?_⟩
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply]
      have hp : word phi 1 ^ f = 1 := by
        have hw : word phi (1 : D) = SemidirectProduct.inr (generatorAut phi) := rfl
        have hg : generatorAut phi ^ f = 1 := by
          apply Subtype.ext
          change phi ^ f = 1
          rw [← hphi]
          exact pow_orderOf_eq_one phi
        rw [hw, ← map_pow, hg, map_one]
      have hper : CyclicNormCarrier.period (normal phi) (word phi 1) = f := by
        change orderOf (QuotientGroup.mk' (normal phi) (word phi 1)) = f
        rw [quotient_word, generator_order, hphi]
      have hmem : word phi 1 ^ CyclicNormCarrier.period (normal phi) (word phi 1) ∈ lower phi u := by
        rw [hper, hp]
        exact (lower phi u).one_mem
      have hgen : Subgroup.zpowers (QuotientGroup.mk' (normal phi) (word phi (1 : D))) = ⊤ := by
        rw [quotient_word]
        exact top_unique (fun a _ => generator_spans phi a)
      refine ⟨1, hM, ?_, ?_, ?_, ?_⟩
      · simpa only [map_one] using Commute.one_left u
      · simpa only [map_one] using CyclicNormCarrier.intersection (normal phi)
          (lower phi u) (word phi 1) (lower_le_normal phi u)
          (word_centralizes phi u 1 hfu (Commute.one_left u)) hmem
      · simpa only [map_one] using CyclicNormCarrier.ambient_cover
          (normal phi) (lower phi u) (word phi 1) hgen
      · simpa only [map_one] using OddClassicalC4LowerR34.positive phi u hu hfu f hphi
    · obtain ⟨M, hM, hc, _, hi, hs, hl⟩ :=
        OddOrthogonalNormCoordinatesR34.original_lower e f hf hcard h2k
          iota hiota phi heSL hphi alpha hneg
      exact ⟨M, hM, hc, hi, hs, hl⟩
  obtain ⟨M, hM, hc, hi, hs, ⟨low⟩⟩ := hnative
  exact ⟨M, OddOrthogonalLowerExtensionR34.from_norm_line block hblock theta hspin
    hnonabelian phi (qFrobeniusEquiv F k) he M hM hfu hc hi hs alpha low⟩

end Feit.OddOrthogonalOriginalLowerR34
