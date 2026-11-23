import Feit.OddClassicalC4LowerR34
import Feit.OddSymplecticDescent2R34

/-! The ordinary-f norm and the same C4 line on the original first
symplectic plane. The actual subsystem is SL2, including at rank two. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticNorm2R34
open Matrix FieldPrimeCyclicTwelveMatricesR32
open OddSymplecticRotation2R34 OddSymplecticDescent2R34
open TrialityUnipotentOddCoordinatesR33
open TrialityUnipotentOddTorusR33 TrialityUnipotentOddFrobeniusR33
open TrialityUnipotentNormCarrierR32 CyclicAutomorphismAmbient
open FiniteTorusCharacterFourierR3 FiniteTorusNormR3 FiniteFieldFixedMatricesR3
open scoped MatrixGroups

variable {k L : Type*} [Field k] [Finite k] [Field L]

def RotationCoordinates (M : SL(2, k)) : Prop :=
  ∃ a b : k, (M : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a]

theorem map_quarter (e : k →+* L) :
    SpecialLinearGroup.map e (quarter : SL(2, k)) = (quarter : SL(2, L)) := by
  apply Subtype.ext
  change ((quarter : SL(2, k)) : Matrix (Fin 2) (Fin 2) k).map e =
    ((quarter : SL(2, L)) : Matrix (Fin 2) (Fin 2) L)
  rw [SL2BruhatCoordinatesR19.weyl_inv_coe, SL2BruhatCoordinatesR19.weyl_inv_coe]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

theorem descend_rotation_coordinates (e : k →+* L) (tau : MulAut Lˣ) (f : ℕ)
    (i : L) (hi : i ^ 2 = -1) (h2 : (2 : L) ≠ 0)
    (hg : ∀ (t : fixedTorus tau f) a b,
      rotation2 i hi h2 t.val a b ^ Nat.card k = rotation2 i hi h2 t.val a b)
    (t : fixedTorus tau f) :
    RotationCoordinates (descend e
      ((rotation2Hom i hi h2).comp (fixedTorus tau f).subtype) hg t) := by
  let g := (rotation2Hom i hi h2).comp (fixedTorus tau f).subtype
  let M := descend e g hg t
  have hm (a b : Fin 2) : e (M a b) = rotation2 i hi h2 t.val a b :=
    congrArg (fun X : SL(2, L) => X a b) (descend_map e g hg t)
  have ha : e (M 0 0) = TrialityUnipotentOddCoordinatesR33.realPart t.val := hm 0 0
  have hb : e (M 1 0) = imagPart i t.val := hm 1 0
  refine ⟨M 0 0, M 1 0, ?_⟩
  ext a b
  apply e.injective
  rw [hm]
  fin_cases a <;> fin_cases b <;> simp [rotation2, ha, hb]

variable {D F : Type*} [Group D] [Finite D] [Field F] [Finite F]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/-- Native first-plane norm, full cyclic carrier geometry, and the same chosen line. -/
theorem original_lower (e : k →+* L) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (iota : SL(2, k) →* D) (hiota : Function.Injective iota) (phi : MulAut D)
    (he : ∀ M, phi (iota M) = iota (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M))
    (hphi : orderOf phi = f) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) :
    ∃ M : SL(2, k), RotationCoordinates M ∧ Commute (iota M) (iota quarter) ∧
      word phi (iota M) ^ f = SemidirectProduct.inl ((iota quarter) ^ 2) ∧
      CyclicNormCarrier.carrier (lower phi (iota quarter)) (word phi (iota M)) ⊓
        normal phi = lower phi (iota quarter) ∧
      normal phi ⊔ CyclicNormCarrier.carrier (lower phi (iota quarter))
        (word phi (iota M)) = ⊤ ∧
      Nonempty (TrialityUnipotentC4LineR32.Data phi (iota quarter) (iota M) alpha) := by
  have h2 : (2 : L) ≠ 0 := by
    intro h
    apply h2k
    apply e.injective
    simpa only [map_ofNat, map_zero] using h
  obtain ⟨i, hi, tau, hc, hneg, hN⟩ := exists_rotation_norm_data F L f hf h2
  let g := (rotation2Hom i hi h2).comp (fixedTorus tau f).subtype
  have hg : ∀ t a b, g t a b ^ Nat.card k = g t a b := by
    intro t a b
    have h := parameter_entries_fixed f hcard tau i hi h2 hc t a.castSucc b.castSucc
    change rotation i hi h2 t.val a.castSucc b.castSucc ^ Nat.card k =
      rotation i hi h2 t.val a.castSucc b.castSucc at h
    change rotation2 i hi h2 t.val a b ^ Nat.card k = rotation2 i hi h2 t.val a b
    fin_cases a <;> fin_cases b <;> simpa [rotation2, rotation] using h
  let d : fixedTorus tau f →* SL(2, k) := descend e g hg
  have hbase (a : k) : e (qFrobeniusEquiv F k a) = qFrobeniusEquiv F L (e a) := by
    rw [qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, map_pow]
  have hd (t : fixedTorus tau f) : d (torusAutomorphism tau f t) =
      SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom (d t) := by
    apply descend_equivariant e g hg (torusAutomorphism tau f)
      (qFrobeniusEquiv F k) (qFrobeniusEquiv F L) hbase
    intro t
    exact rotation2_covariance i hi h2 tau (qFrobeniusEquiv F L) hc t.val
  have hcomm (t : fixedTorus tau f) : Commute (d t) (quarter : SL(2, k)) := by
    apply descend_commutes e g hg quarter
    intro t
    rw [map_quarter]
    exact rotation2_commutes_quarter i hi h2 t.val
  have hvalue : d (negOne tau f hneg) = (quarter : SL(2, k)) ^ 2 := by
    apply descend_value e g hg
    rw [map_pow, map_quarter]
    exact rotation2_neg_one i hi h2
  have hu : orderOf (iota quarter) = 4 :=
    (orderOf_injective iota hiota _).trans (quarter_order h2k)
  have hfu : phi (iota quarter) = iota quarter := by rw [he, map_quarter]
  have hequiv (t : fixedTorus tau f) : (iota.comp d) (torusAutomorphism tau f t) =
      phi ((iota.comp d) t) := by
    change iota (d (torusAutomorphism tau f t)) = phi (iota (d t))
    rw [hd, he]
  have hcommD (t : fixedTorus tau f) : Commute ((iota.comp d) t) (iota quarter) :=
    (hcomm t).map iota
  have hvalueD : (iota.comp d) (negOne tau f hneg) = (iota quarter) ^ 2 := by
    change iota (d (negOne tau f hneg)) = _
    rw [hvalue, map_pow]
  obtain ⟨t, _, hp, hint, hcover, hline⟩ := OddClassicalC4LowerR34.negative_from_norm
    phi (torusAutomorphism tau f) (iota.comp d) f hphi hequiv
    (iota quarter) hu hfu hcommD (negOne tau f hneg) (negOne_fixed tau f hneg)
    hvalueD (restricted_norm_surjective tau f hN) alpha halpha
  exact ⟨d t, descend_rotation_coordinates e tau f i hi h2 hg t,
    hcommD t, hp, hint, hcover, hline⟩

end Feit.OddSymplecticNorm2R34
