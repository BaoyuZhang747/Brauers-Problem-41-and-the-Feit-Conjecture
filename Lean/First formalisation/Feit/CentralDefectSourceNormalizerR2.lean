import Feit.CentralDefectSylowCoverR2
import Feit.CentralDefectNormalizerGeometryR2

/-! The normalizer geometry specialized to the already constructed source
group E=TQ and the original subgroup B of Out(T). A surjection from the
actual outer-action quotient to B is derived, so B nontrivial gives the
proper-normalizer argument without a new noncentrality premise.

The three hypotheses concerning D remain explicit general group facts:
E=TD, central intersection, and C_E(T)≤D. They do not assert block or defect
provenance and do not replace the required published block input. -/

noncomputable section
namespace Feit.CentralDefectSylowCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

@[simp] theorem source_action_embedding (t : T) :
    (action χ R hχ hfaithful B (embedding χ R hχ hfaithful B t) : MulAut T) =
      MulAut.conj t := CentralDefectOuterPreimageR2.action_embedding χ R hχ hfaithful B t

def sourceOuterProjection : Ambient χ R hχ hfaithful B →* B :=
  (CentralDefectOuterPreimageR2.outerProjection B).comp (action χ R hχ hfaithful B)

theorem sourceOuterProjection_surjective
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) : Function.Surjective (sourceOuterProjection χ R hχ hfaithful B) :=
  (CentralDefectOuterPreimageR2.outerProjection_surjective B).comp
    (action_surjective χ R hχ hfaithful B hB hBtwo)

theorem normal_le_sourceOuterProjection_ker :
    normal χ R hχ hfaithful B ≤ (sourceOuterProjection χ R hχ hfaithful B).ker := by
  intro n hn
  obtain ⟨t, ht⟩ := (normalEquiv χ R hχ hfaithful B).surjective ⟨n, hn⟩
  have htn : embedding χ R hχ hfaithful B t = n := congrArg Subtype.val ht
  rw [← htn]
  change sourceOuterProjection χ R hχ hfaithful B (embedding χ R hχ hfaithful B t) = 1
  apply Subtype.ext
  change outerAutomorphismMap T
    (action χ R hχ hfaithful B (embedding χ R hχ hfaithful B t) : MulAut T) = 1
  rw [source_action_embedding]
  exact (QuotientGroup.eq_one_iff (MulAut.conj t)).mpr ⟨t, rfl⟩

theorem centralizer_le_sourceOuterProjection_ker :
    Subgroup.centralizer (normal χ R hχ hfaithful B : Set (Ambient χ R hχ hfaithful B)) ≤
      (sourceOuterProjection χ R hχ hfaithful B).ker := by
  intro c hc
  have ha : (action χ R hχ hfaithful B c : MulAut T) = 1 := by
    apply MulEquiv.ext
    intro t
    have hfix : conjugationAction (normal χ R hχ hfaithful B) c
        (normalEquiv χ R hχ hfaithful B t) = normalEquiv χ R hχ hfaithful B t := by
      apply Subtype.ext
      change c * embedding χ R hχ hfaithful B t * c⁻¹ = embedding χ R hχ hfaithful B t
      have hcomm : embedding χ R hχ hfaithful B t * c =
          c * embedding χ R hχ hfaithful B t :=
        hc (embedding χ R hχ hfaithful B t) (normalEquiv χ R hχ hfaithful B t).property
      rw [← hcomm, mul_inv_cancel_right]
    exact (normalEquiv χ R hχ hfaithful B).injective
      ((normalEquiv_conjugation χ R hχ hfaithful B c t).symm.trans hfix)
  change sourceOuterProjection χ R hχ hfaithful B c = 1
  apply Subtype.ext
  change outerAutomorphismMap T (action χ R hχ hfaithful B c : MulAut T) = 1
  rw [ha, map_one]

/-- The original B is a quotient of the actual outer-action quotient of
the constructed group, through the explicitly proved action. -/
def actualOuterToB :
    (conjugationImage (normal χ R hχ hfaithful B)) ⧸ innerActionSubgroup (normal χ R hχ hfaithful B)
      →* B :=
  (QuotientGroup.lift _ (sourceOuterProjection χ R hχ hfaithful B)
    (sup_le (normal_le_sourceOuterProjection_ker χ R hχ hfaithful B)
      (centralizer_le_sourceOuterProjection_ker χ R hχ hfaithful B))).comp
    (outerActionQuotientEquiv (normal χ R hχ hfaithful B)).toMonoidHom

theorem actualOuterToB_surjective
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) : Function.Surjective (actualOuterToB χ R hχ hfaithful B) :=
  (QuotientGroup.lift_surjective_of_surjective _ _
    (sourceOuterProjection_surjective χ R hχ hfaithful B hB hBtwo)
    (sup_le (normal_le_sourceOuterProjection_ker χ R hχ hfaithful B)
      (centralizer_le_sourceOuterProjection_ker χ R hχ hfaithful B))).comp
    (outerActionQuotientEquiv (normal χ R hχ hfaithful B)).surjective

/-- Full normalizer group geometry for the same constructed E and same D.
Nontriviality is the original B's, rather than an assumed action conclusion. -/
theorem source_normalizer_geometry
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) [Nontrivial B]
    (D : Subgroup (Ambient χ R hχ hfaithful B))
    (hfactor : normal χ R hχ hfaithful B ⊔ D = ⊤)
    (hintersection : normal χ R hχ hfaithful B ⊓ D ≤
      (Subgroup.center (normal χ R hχ hfaithful B)).map (normal χ R hχ hfaithful B).subtype)
    (hcentralizer : Subgroup.centralizer
      (normal χ R hχ hfaithful B : Set (Ambient χ R hχ hfaithful B)) ≤ D) :
    MatchedPairGeometry (normal χ R hχ hfaithful B) (CentralDefectNormalizerGeometryR2.lower D) := by
  let := (actualOuterToB_surjective χ R hχ hfaithful B hB hBtwo).nontrivial
  exact CentralDefectNormalizerGeometryR2.geometry (normal χ R hχ hfaithful B) D
    hfactor hintersection hcentralizer

end Feit.CentralDefectSylowCoverR2
