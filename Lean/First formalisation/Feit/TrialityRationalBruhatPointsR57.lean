import Feit.TrialityFixedBorelGeometryR55
import Feit.TrialityOriginalBorelContextR55
import Feit.GroupSchemeNormTransportR12

/-! Project the published rational Bruhat coordinates on the SAME algebraic
point carrier to the literal fixed Borel and point normalizer. The original
application takes AD to be source69's adjoint D4, Nalg its algebraic torus
normalizer, and the fixed Weyl labels and Ucell to be those of MT24.1.
Only the inclusion of algebraic-normalizer points in the point normalizer
is used. No equality of normalizers, new algebraic model, or character
conclusion is asserted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityRationalBruhatPointsR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 TrialityFixedBorelGeometryR55
open TrialityOriginalBorelContextR55 (AmbientGeometry)

/-- Forget the unique cell index and the smaller positive-root factor in
the original MT24.1 coordinates, retaining exactly their scheme point maps.
The target is on definitionally the same fixed group as the Borel caller. -/
theorem ordinary_bruhat
    (k : Type) [Field k]
    (AD Nalg : Grp (Over (Spec (CommRingCat.of k))))
    (F Fp : End AD) (FN : End Nalg) (iN : Nalg ⟶ AD)
    (hN : FN ≫ iN = iN ≫ F)
    (g : AmbientGeometry (pointEnd k F) (pointEnd k Fp))
    (hNmem : ∀ n : base k ⟶ Nalg.X,
      pointMap k iN n ∈ Subgroup.normalizer (g.T : Set (base k ⟶ AD.X)))
    {W0 : Type*} (graph0 : Equiv.Perm W0)
    (rep : {w : W0 // graph0 w = w} → fixedPoints k FN)
    (Ucell : {w : W0 // graph0 w = w} → Subgroup (base k ⟶ AD.X))
    (hcell : ∀ w, Ucell w ≤ g.U)
    (hMT : ∀ z : fixedPoints k F,
      ∃ w : {w : W0 // graph0 w = w}, ∃ u : Ucell w, ∃ b : g.B,
        pointEnd k F u.val = u.val ∧ pointEnd k F b.val = b.val ∧
        z.val = u.val * pointMap k iN (rep w).val * b.val) :
    ∀ z : fixedPoints k F,
      ∃ n : fixedPart (pointEnd k F)
          (Subgroup.normalizer (g.T : Set (base k ⟶ AD.X))),
      ∃ p r : fixedPart (pointEnd k F) g.B,
        z = (p : fixedPoints k F) * (n : fixedPoints k F) *
          (r : fixedPoints k F) := by
  intro z
  obtain ⟨w, u, b, huf, hbf, hz⟩ := hMT z
  have hnf : pointEnd k F (pointMap k iN (rep w).val) =
      pointMap k iN (rep w).val := by
    exact ((point_intertwines k iN FN F hN) (rep w).val).symm.trans
      (congrArg (pointMap k iN) (rep w).property)
  let n : fixedPart (pointEnd k F)
      (Subgroup.normalizer (g.T : Set (base k ⟶ AD.X))) :=
    ⟨⟨pointMap k iN (rep w).val, hnf⟩, hNmem (rep w).val⟩
  let p : fixedPart (pointEnd k F) g.B :=
    ⟨⟨u.val, huf⟩, g.hUB (hcell w u.property)⟩
  let r : fixedPart (pointEnd k F) g.B := ⟨⟨b.val, hbf⟩, b.property⟩
  refine ⟨n, p, r, ?_⟩
  apply Subtype.ext
  exact hz

end Feit.TrialityRationalBruhatPointsR57
