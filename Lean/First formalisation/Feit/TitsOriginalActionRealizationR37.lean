import Feit.TitsAutomorphismGeometryR37
import Feit.CyclotomicMatchedRealization
import Feit.ConjugationImageTransport

/-! Retain the actual fixed-row pair while identifying its normal subgroup
and full action with the original simple group and its character stabilizer.
The only outside element is the actual table element, without a split model. -/
noncomputable section
namespace Feit.TitsOriginalActionRealizationR37

theorem exists_same_original_realization
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnonabelian : ¬ IsMulCommutative G)
    (rho : OrdinaryIrreducibleCharacter G)
    (hindex : (innerAutomorphisms G).index = 2)
    (a : MulAut G) (ha : a ∉ innerAutomorphisms G)
    (hfixed : ∀ g : G, rho.character (a g) = rho.character g)
    (H : Subgroup (MulAut G))
    (theta : OrdinaryIrreducibleCharacter (innerAutomorphisms G))
    (X : OrdinaryIrreducibleCharacter (MulAut G))
    (hX : ∀ g : G, X.character (MulAut.conj g) = rho.character g)
    (P : CyclotomicMatchedPairData (innerAutomorphisms G) H theta
      (conjugationImage (innerAutomorphisms G)))
    (hupper : ∀ b : MulAut G, (P.upper.character b : ℂ) = X.character b) :
    ∃ D : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      D.ambient = MulAut G ∧ HEq D.normal (innerAutomorphisms G) ∧
      HEq D.lower H ∧ HEq D.pair.upper P.upper ∧ HEq D.pair.lower P.lower ∧
      D.pair.alpha.field = P.alpha.field ∧
      D.pair.lowerDimension = P.lowerDimension := by
  have hinj := (TitsAutomorphismGeometryR37.center_and_inner_centralizer
    G hnonabelian).2.1
  let e0 : G ≃* innerAutomorphisms G :=
    MulEquiv.ofBijective (MulAut.conj : G →* MulAut G).rangeRestrict
      ⟨fun _ _ h => hinj (congrArg Subtype.val h),
        (MulAut.conj : G →* MulAut G).rangeRestrict_surjective⟩
  let e : innerAutomorphisms G ≃* G := e0.symm
  have he (n : innerAutomorphisms G) : MulAut.conj (e n) = n.val :=
    congrArg Subtype.val (e0.apply_symm_apply n)
  have hcompat (b : MulAut G) (n : innerAutomorphisms G) :
      e (conjugationAction (innerAutomorphisms G) b n) = b (e n) := by
    apply hinj
    calc
      MulAut.conj (e (conjugationAction (innerAutomorphisms G) b n)) =
          b * n.val * b⁻¹ := he _
      _ = b * MulAut.conj (e n) * b⁻¹ := by rw [he]
      _ = MulAut.conj (b (e n)) := by
        ext x
        simp [MulAut.conj_apply, map_mul, map_inv]
  have himage :
      (conjugationImage (innerAutomorphisms G)).map
        (MulAut.congr e).toMonoidHom = ⊤ := by
    rw [conjugationImage_map_congr (innerAutomorphisms G) e
      (MonoidHom.id (MulAut G)) hcompat]
    ext b
    constructor
    · intro _; trivial
    · intro _; exact ⟨b, rfl⟩
  have hfull : rho.automorphismStabilizer = ⊤ :=
    (TitsAutomorphismGeometryR37.index_two_full_stabilizer
      (innerAutomorphisms G) rho.automorphismStabilizer hindex
      rho.inner_le_automorphismStabilizer a ha).1 hfixed
  have htrace (n : innerAutomorphisms G) :
      (P.upper.character n.val : ℂ) = rho.character (e n) := by
    rw [hupper, ← he n]
    exact hX (e n)
  let D := P.realizationOfUpperTrace rho rho.automorphismStabilizer e htrace
    (himage.trans hfull.symm)
  exact ⟨D, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

end Feit.TitsOriginalActionRealizationR37
