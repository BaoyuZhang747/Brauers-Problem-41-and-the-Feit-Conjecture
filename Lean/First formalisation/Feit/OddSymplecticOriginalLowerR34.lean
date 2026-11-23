import Feit.OddSymplecticNorm2R34
import Feit.OddSymplecticTwoPlaneR34
import Feit.OddSymplecticTorusR34
import Feit.OddClassicalLowerExtensionR34

/-! The original odd-C lower line from literal first-plane and simultaneous
blocks, including rank two. The split/nonsplit quadratic-algebra dictionary
supplies coordinates; finite-field norms and all lower geometry are native. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticOriginalLowerR34
open Matrix CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open OddSymplecticNorm2R34 OddSymplecticTorusR34 OddSymplecticTwoPlaneR34
open FieldPrimeCyclicTwelveMatricesR32 FiniteFieldFixedMatricesR3
open scoped MatrixGroups

variable {D G C F k L E P : Type*} [Group D] [Finite D] [Group G] [CommGroup C]
  [Field F] [Finite F] [Field k] [Finite k] [Field L]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field E] [Finite E] [Algebra k E] [Fintype P] [DecidableEq P]

/-- Same-alpha full lower conclusion on the original scalar quotient. -/
theorem original_lower
    (e : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (p0 p1 : P) (hne : p1 ≠ p0)
    (rho : G →* GL (Fin 2 × P) k) (hrho : Function.Injective rho) (pi : G →* D)
    (first : SL(2, k) →* G) (simultaneous : GL (Fin 2) k →* G)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × P) (Fin 2 × P) k) = firstMatrix p0 M)
    (hsim : ∀ B, (rho (simultaneous B) : Matrix (Fin 2 × P) (Fin 2 × P) k) = sameMatrix B)
    (hker : ∀ g, pi g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × P) c)
    (q : C →* GL (Fin 2) k)
    (hqcoord : ∀ z, ∃ a b : k, (q z : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a])
    (hcases : (∃ es : (kˣ × kˣ) ≃* C,
        ∀ a b, GeneralLinearGroup.det (q (es (a, b))) = a * b) ∨
      (∃ en : Eˣ ≃* C,
        ∀ z, GeneralLinearGroup.det (q (en z)) = Units.map (Algebra.norm k (S := E)) z))
    (theta : D →* SquareClasses k)
    (htheta : ∀ B, theta (pi (simultaneous B)) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det B))
    (hfirstS : ∀ M, theta (pi (first M)) = 1)
    (hnonabelian : ∃ a b : theta.ker, a * b ≠ b * a)
    (phi : MulAut D) (hphi : orderOf phi = f) (tauC : MulAut C)
    (heFirst : ∀ M, phi (pi (first M)) = pi (first
      (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M)))
    (heSim : ∀ B, phi (pi (simultaneous B)) = pi (simultaneous
      (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom B)))
    (heq : ∀ z, GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom (q z) = q (tauC z))
    (alpha : cyclotomicClosureˣ)
    (hchoice : alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ M : SL(2, k),
      let C0 := lower phi (pi (first quarter))
      let W := CyclicNormCarrier.carrier C0 (word phi (pi (first M)))
      let T := CyclicLiftGeometryR14.lower phi (torus (pi.comp simultaneous) q)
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
  let iota : SL(2, k) →* D := pi.comp first
  let b : GL (Fin 2) k →* D := pi.comp simultaneous
  let u := iota (quarter : SL(2, k))
  let T0 := torus b q
  have hiota : Function.Injective iota :=
    first_injective p0 p1 hne rho pi first simultaneous hfirst hsim hker
  have heSL (M : SL(2, k)) : phi (iota M) =
      iota (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M) := heFirst M
  have hu : orderOf u = 4 := (orderOf_injective iota hiota _).trans (quarter_order h2k)
  have hfu : phi u = u := by
    change phi (iota quarter) = iota quarter
    rw [heSL, map_quarter]
  have huS : u ∈ theta.ker := hfirstS quarter
  have hdis : iota.range ⊓ b.range = ⊥ :=
    first_simultaneous_disjoint p0 p1 hne rho pi first simultaneous hfirst hsim hker
  have hCT : Subgroup.zpowers u ⊓ T0 = ⊥ := by
    apply bot_unique
    have hC : Subgroup.zpowers u ≤ iota.range := Subgroup.zpowers_le.mpr ⟨quarter, rfl⟩
    have hT : T0 ≤ b.range := by
      rintro x ⟨z, rfl⟩
      exact ⟨q z, rfl⟩
    exact (inf_le_inf hC hT).trans hdis.le
  have hrot : ∀ M : SL(2, k), RotationCoordinates M →
      iota M ∈ Subgroup.centralizer (T0 : Set D) := by
    rintro M ⟨a, d, hm⟩ t ⟨z, rfl⟩
    obtain ⟨c, v, hz⟩ := hqcoord z
    have hcomm : Commute (M : Matrix (Fin 2) (Fin 2) k)
        (q z : Matrix (Fin 2) (Fin 2) k) := by
      rw [hm, hz]
      exact rotation_matrices_commute a d c v
    exact ((first_simultaneous_commute p0 rho hrho first simultaneous hfirst hsim M (q z) hcomm).map pi).eq.symm
  have hquarter : RotationCoordinates (quarter : SL(2, k)) := by
    refine ⟨0, -1, ?_⟩
    rw [SL2BruhatCoordinatesR19.weyl_inv_coe]
    simp
  have hTphi : T0.map phi.toMonoidHom = T0 :=
    torus_field_stable b q phi (qFrobeniusEquiv F k) tauC heSim heq
  have hdet : Function.Surjective (GeneralLinearGroup.det.comp q) := by
    rcases hcases with ⟨es, hes⟩ | ⟨en, hen⟩
    · exact split_det_surjective q es hes
    · exact nonsplit_det_surjective q en hen
  have hST : theta.ker ⊔ T0 = ⊤ := kernel_torus_cover b q theta htheta hdet
  have hTab : ∀ a d : T0, a * d = d * a := torus_abelian b q
  have hnative : ∃ M : SL(2, k), RotationCoordinates M ∧ Commute (iota M) u ∧
      CyclicNormCarrier.carrier (lower phi u) (word phi (iota M)) ⊓ normal phi = lower phi u ∧
      normal phi ⊔ CyclicNormCarrier.carrier (lower phi u) (word phi (iota M)) = ⊤ ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi u (iota M) alpha) := by
    rcases hchoice with hpos | hneg
    · subst alpha
      have hM : RotationCoordinates (1 : SL(2, k)) := by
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
        OddSymplecticNorm2R34.original_lower e f hf hcard h2k iota hiota phi heSL hphi alpha hneg
      exact ⟨M, hM, hc, hi, hs, hl⟩
  obtain ⟨M, hM, hc, hi, hs, ⟨low⟩⟩ := hnative
  exact ⟨M, OddClassicalLowerExtensionR34.from_norm_line phi theta.ker T0 u (iota M)
    huS hCT hTphi (hrot quarter hquarter) (hrot M hM) hST hTab hnonabelian hfu hc hi hs alpha low⟩

end Feit.OddSymplecticOriginalLowerR34
