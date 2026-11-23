import Feit.OddOrthogonalSpinorTorusR34
import Feit.OddClassicalDiagonalJoinR34
import Feit.CyclicLiftGeometryR14

/-! The original odd-B lower subgroup, from the exact block/spinor dictionary.
The norm word supplies W intersection D; the diagonal join is constructed here.
Only the chosen rotations commute with the third torus. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalLowerGeometryR34
open Matrix CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open OddOrthogonalSpinorTorusR34 OddOrthogonalThirdTorusR34
open OddOrthogonalNormCoordinatesR34 FieldPrimeCyclicTwelveMatricesR32
open scoped MatrixGroups

variable {k D : Type*} [Field k] [Finite k] [Group D] [Finite D]

private theorem join_abelian {A : Type*} [Group A] (H K : Subgroup A)
    (hH : H ≤ Subgroup.centralizer (H : Set A))
    (hK : K ≤ Subgroup.centralizer (K : Set A))
    (hHK : H ≤ Subgroup.centralizer (K : Set A)) :
    H ⊔ K ≤ Subgroup.centralizer (H ⊔ K : Subgroup A) := by
  apply sup_le
  · exact Subgroup.le_centralizer_iff.mpr
      (sup_le hH (Subgroup.le_centralizer_iff.mp hHK))
  · exact Subgroup.le_centralizer_iff.mpr (sup_le hHK hK)

/-- The norm carrier is abelian only because its base is the selected C4. -/
theorem carrier_abelian (phi : MulAut D) (u x : D)
    (hfu : phi u = u) (hx : Commute x u) :
    ∀ a b : CyclicNormCarrier.carrier (lower phi u) (word phi x), a * b = b * a := by
  have hC : lower phi u ≤ Subgroup.centralizer (lower phi u : Set (Ambient phi)) := by
    change Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi) ≤ Subgroup.centralizer ((Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi) : Subgroup (Ambient phi)) : Set (Ambient phi))
    exact Subgroup.le_centralizer _
  have hW := join_abelian (lower phi u) (Subgroup.zpowers (word phi x)) hC
    (Subgroup.le_centralizer _) (Subgroup.le_centralizer_iff.mpr
      (Subgroup.zpowers_le.mpr (word_centralizes phi u x hfu hx)))
  intro a b
  exact Subtype.ext (hW b.property a a.property)

theorem rotation_centralizes (block : GL (Fin 3) k →* D)
    (M : SL(3, k)) (hM : RotationCoordinates M) :
    block (SpecialLinearGroup.toGL M) ∈ Subgroup.centralizer (torus block : Set D) := by
  rintro t ⟨a, rfl⟩
  exact ((rotation_commutes_third M hM a).map block).eq.symm

/-- Native geometry; hWD and hDW are outputs of the ordinary-period norm proof. -/
theorem original_geometry
    (block : GL (Fin 3) k →* D) (hblock : Function.Injective block)
    (theta : D →* SquareClasses k)
    (hspin : ∀ g, theta (block g) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
    (phi : MulAut D) (sigma : k ≃+* k)
    (he : ∀ M, phi (block M) = block (GeneralLinearGroup.map sigma.toRingHom M))
    (M : SL(3, k)) (hM : RotationCoordinates M)
    (hWD : CyclicNormCarrier.carrier
      (lower phi (block (SpecialLinearGroup.toGL blockQuarter)))
      (word phi (block (SpecialLinearGroup.toGL M))) ⊓ normal phi =
        lower phi (block (SpecialLinearGroup.toGL blockQuarter)))
    (hDW : normal phi ⊔ CyclicNormCarrier.carrier
      (lower phi (block (SpecialLinearGroup.toGL blockQuarter)))
      (word phi (block (SpecialLinearGroup.toGL M))) = ⊤) :
    let C := lower phi (block (SpecialLinearGroup.toGL blockQuarter))
    let W := CyclicNormCarrier.carrier C (word phi (block (SpecialLinearGroup.toGL M)))
    let T := CyclicLiftGeometryR14.lower phi (torus block)
    let N := CyclicLiftGeometryR14.lower phi theta.ker
    C ≤ N ∧ C ⊓ T = ⊥ ∧ W ≤ Subgroup.normalizer (T : Set (Ambient phi)) ∧
      N ⊔ T = normal phi ∧ (W ⊔ T) ⊓ N = C ⊔ (T ⊓ N) ∧
      N ⊔ (W ⊔ T) = ⊤ ∧ C ⊔ T ≤ Subgroup.centralizer (C ⊔ T : Subgroup (Ambient phi)) := by
  dsimp only
  let u := block (SpecialLinearGroup.toGL (blockQuarter : SL(3, k)))
  let C := lower phi u
  let W := CyclicNormCarrier.carrier C (word phi (block (SpecialLinearGroup.toGL M)))
  let T := CyclicLiftGeometryR14.lower phi (torus block)
  let N := CyclicLiftGeometryR14.lower phi theta.ker
  have hCspecial : C ≤ CyclicLiftGeometryR14.lower phi
      (block.comp SpecialLinearGroup.toGL).range := by
    apply Subgroup.zpowers_le.mpr
    exact ⟨u, ⟨blockQuarter, rfl⟩, rfl⟩
  have hCN : C ≤ N := hCspecial.trans
    (Subgroup.map_mono (special_le_kernel block theta hspin))
  have hCT : C ⊓ T = ⊥ := by
    apply bot_unique
    have hdis := congrArg (fun H : Subgroup D => H.map
      (SemidirectProduct.inl : D →* Ambient phi))
        (OddOrthogonalSpinorTorusR34.special_torus_disjoint block hblock)
    rw [Subgroup.map_inf _ _ _ SemidirectProduct.inl_injective, Subgroup.map_bot] at hdis
    exact (inf_le_inf_right T hCspecial).trans hdis.le
  have huT : u ∈ Subgroup.centralizer (torus block : Set D) :=
    rotation_centralizes block blockQuarter quarter_coordinates
  have hCTcomm : C ≤ Subgroup.centralizer (T : Set (Ambient phi)) := by
    apply Subgroup.zpowers_le.mpr
    rintro t ⟨a, ha, rfl⟩
    exact congrArg (SemidirectProduct.inl : D →* Ambient phi) (huT a ha)
  have hnorm : W ≤ Subgroup.normalizer (T : Set (Ambient phi)) := by
    apply sup_le
    · exact hCTcomm.trans (Subgroup.centralizer_le_normalizer _)
    · apply Subgroup.zpowers_le.mpr
      exact CyclicLiftGeometryR14.lift_normalizes phi (torus block)
        (block (SpecialLinearGroup.toGL M)) (torus_field_stable block phi sigma he)
        (Subgroup.centralizer_le_normalizer _ (rotation_centralizes block M hM))
  have hNT : N ⊔ T = normal phi := by
    change theta.ker.map _ ⊔ (torus block).map _ = normal phi
    rw [← Subgroup.map_sup, kernel_torus_cover block theta hspin, ← MonoidHom.range_eq_map]
    exact SemidirectProduct.range_inl_eq_ker_rightHom
  have hCC : C ≤ Subgroup.centralizer (C : Set (Ambient phi)) := by
    change Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi) ≤ Subgroup.centralizer ((Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi) : Subgroup (Ambient phi)) : Set (Ambient phi))
    exact Subgroup.le_centralizer _
  have hTT : T ≤ Subgroup.centralizer (T : Set (Ambient phi)) := by
    rintro t ⟨a, ha, rfl⟩ s ⟨b, hb, rfl⟩
    exact congrArg (SemidirectProduct.inl : D →* Ambient phi)
      (congrArg Subtype.val (torus_abelian block ⟨b, hb⟩ ⟨a, ha⟩))
  exact ⟨hCN, hCT, hnorm, hNT,
    OddClassicalDiagonalJoinR34.intersection (normal phi) N C W T
      (CyclicLiftGeometryR14.lower_le_normal phi theta.ker)
      (CyclicLiftGeometryR14.lower_le_normal phi (torus block)) hWD hCN hnorm,
    OddClassicalDiagonalJoinR34.supplement (normal phi) N W T hNT hDW,
    join_abelian C T hCC hTT hCTcomm⟩

/-- Nonabelianness of the original Omega makes the abelian lower subgroup proper. -/
theorem proper_lower (phi : MulAut D) (S : Subgroup D)
    (hnonabelian : ∃ a b : S, a * b ≠ b * a)
    (C W T : Subgroup (Ambient phi))
    (hintersection : (W ⊔ T) ⊓ CyclicLiftGeometryR14.lower phi S =
      C ⊔ (T ⊓ CyclicLiftGeometryR14.lower phi S))
    (hab : C ⊔ T ≤ Subgroup.centralizer (C ⊔ T : Subgroup (Ambient phi))) :
    (W ⊔ T) ⊓ CyclicLiftGeometryR14.lower phi S < CyclicLiftGeometryR14.lower phi S := by
  apply lt_of_le_of_ne inf_le_right
  intro heq
  have hle : CyclicLiftGeometryR14.lower phi S ≤ C ⊔ T := by
    rw [← heq, hintersection]
    exact sup_le le_sup_left (inf_le_left.trans le_sup_right)
  obtain ⟨a, b, hn⟩ := hnonabelian
  apply hn
  apply Subtype.ext
  apply SemidirectProduct.inl_injective (φ := (Subgroup.zpowers phi).subtype)
  exact hab (hle ⟨b, b.property, rfl⟩) _ (hle ⟨a, a.property, rfl⟩)

end Feit.OddOrthogonalLowerGeometryR34
