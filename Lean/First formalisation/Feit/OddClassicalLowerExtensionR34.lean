import Feit.OddOrthogonalLowerGeometryR34

/-! The full odd-classical lower line from a native norm carrier and an
original diagonal torus. All groups are abstract here: no GL3 or spinor
dictionary is required. The same chosen line extends once across the torus,
with exact lower field Q(i) and the same ambient quotient returns. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddClassicalLowerExtensionR34
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32

variable {D : Type*} [Group D] [Finite D]

/-- Extend the native norm line across the original stable diagonal torus. -/
theorem from_norm_line (phi : MulAut D) (S T0 : Subgroup D) (u x : D)
    (huS : u ∈ S) (hCdis : Subgroup.zpowers u ⊓ T0 = ⊥)
    (hTphi : T0.map phi.toMonoidHom = T0)
    (huT : u ∈ Subgroup.centralizer (T0 : Set D))
    (hxT : x ∈ Subgroup.centralizer (T0 : Set D))
    (hST : S ⊔ T0 = ⊤) (hTab : ∀ a b : T0, a * b = b * a)
    (hnonabelian : ∃ a b : S, a * b ≠ b * a)
    (hfu : phi u = u) (hx : Commute x u)
    (hWD : CyclicNormCarrier.carrier (lower phi u) (word phi x) ⊓ normal phi =
      lower phi u)
    (hDW : normal phi ⊔ CyclicNormCarrier.carrier (lower phi u) (word phi x) = ⊤)
    (alpha : cyclotomicClosureˣ) (low : TrialityUnipotentC4LineR32.Data phi u x alpha) :
    let C := lower phi u
    let W := CyclicNormCarrier.carrier C (word phi x)
    let T := CyclicLiftGeometryR14.lower phi T0
    let N := CyclicLiftGeometryR14.lower phi S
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
  let C := lower phi u
  let W := CyclicNormCarrier.carrier C (word phi x)
  let T := CyclicLiftGeometryR14.lower phi T0
  let N := CyclicLiftGeometryR14.lower phi S
  have hND : N ≤ normal phi := CyclicLiftGeometryR14.lower_le_normal phi S
  have hTD : T ≤ normal phi := CyclicLiftGeometryR14.lower_le_normal phi T0
  have hCN : C ≤ N := by
    apply Subgroup.zpowers_le.mpr
    exact ⟨u, huS, rfl⟩
  have hCT : C ⊓ T = ⊥ := by
    have hm := congrArg (fun H : Subgroup D => H.map
      (SemidirectProduct.inl : D →* Ambient phi)) hCdis
    rw [Subgroup.map_inf _ _ _ SemidirectProduct.inl_injective,
      MonoidHom.map_zpowers, Subgroup.map_bot] at hm
    exact hm
  have hCTcomm : C ≤ Subgroup.centralizer (T : Set (Ambient phi)) := by
    apply Subgroup.zpowers_le.mpr
    rintro t ⟨a, ha, rfl⟩
    exact congrArg (SemidirectProduct.inl : D →* Ambient phi) (huT a ha)
  have hn : W ≤ Subgroup.normalizer (T : Set (Ambient phi)) := by
    apply sup_le
    · exact hCTcomm.trans (Subgroup.centralizer_le_normalizer _)
    · apply Subgroup.zpowers_le.mpr
      exact CyclicLiftGeometryR14.lift_normalizes phi T0 x hTphi
        (Subgroup.centralizer_le_normalizer _ hxT)
  have hNT : N ⊔ T = normal phi := by
    change S.map _ ⊔ T0.map _ = normal phi
    rw [← Subgroup.map_sup, hST, ← MonoidHom.range_eq_map]
    exact SemidirectProduct.range_inl_eq_ker_rightHom
  have hCC : C ≤ Subgroup.centralizer (C : Set (Ambient phi)) := by
    change Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi) ≤ Subgroup.centralizer ((Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi) : Subgroup (Ambient phi)) : Set (Ambient phi))
    exact Subgroup.le_centralizer _
  have hTT : T ≤ Subgroup.centralizer (T : Set (Ambient phi)) := by
    rintro t ⟨a, ha, rfl⟩ s ⟨b, hb, rfl⟩
    exact congrArg (SemidirectProduct.inl : D →* Ambient phi)
      (congrArg Subtype.val (hTab ⟨b, hb⟩ ⟨a, ha⟩))
  have hab : C ⊔ T ≤ Subgroup.centralizer (C ⊔ T : Subgroup (Ambient phi)) := by
    apply sup_le
    · exact Subgroup.le_centralizer_iff.mpr
        (sup_le hCC (Subgroup.le_centralizer_iff.mp hCTcomm))
    · exact Subgroup.le_centralizer_iff.mpr (sup_le hCTcomm hTT)
  have hi := OddClassicalDiagonalJoinR34.intersection (normal phi) N C W T
    hND hTD hWD hCN hn
  have hs := OddClassicalDiagonalJoinR34.supplement (normal phi) N W T hNT hDW
  obtain ⟨Y, hYT, hYW⟩ := OddClassicalDiagonalJoinR34.exists_extension
    (normal phi) C W T hTD hWD hCT hn
    (OddOrthogonalLowerGeometryR34.carrier_abelian phi u x hfu hx) low.Y
  refine ⟨Y, hs, OddOrthogonalLowerGeometryR34.proper_lower phi S
    hnonabelian C W T hi hab, hYT, ?_, ?_⟩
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

end Feit.OddClassicalLowerExtensionR34
