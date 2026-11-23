import Feit.E6O8OriginalPairWordsR44

/-! Original O8 supplement from the actual regular-Levi factorization and
the two selected field/graph words. The regular Levi and proper normal
intersection are deliberately different arguments. This consumes the
native word and kernel producers, not abstract desired supplement data.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6O8OriginalPairGeometryR44
open RegularSemilinearExtensionR8 E6O8OriginalFullActorR44

variable {N0 V E : Type} [Group N0] [Group V] [Group E]
  (j : N0 →* V) (c : V →* MulAut N0) (rho : E →* MulAut V)
  (b : E →* MulAut N0) (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))

theorem original_geometry (chi : Irr N0)
    (regularLevi : Subgroup V) (lower P : Subgroup (V ⋊[rho] E))
    (hfactor : ∀ v : V, ∃ n : N0, ∃ l ∈ regularLevi, v = j n * l)
    (hregularP : regularLevi.map SemidirectProduct.inl ≤ P)
    (gammaWord fieldWord : V ⋊[rho] E)
    (hgamma : gammaWord ∈ P) (hfield : fieldWord ∈ P)
    (himage : (actor j c rho b hj hc hb chi).map SemidirectProduct.rightHom ≤
      Subgroup.closure {gammaWord.right, fieldWord.right})
    (hintersection : (special j rho).range ⊓ P = lower)
    (hproper : lower < (special j rho).range)
    (hCP : Subgroup.centralizer ((special j rho).range : Set (V ⋊[rho] E)) ≤ P) :
    let A := actor j c rho b hj hc hb chi
    let N := normal j c rho b hj hc hb chi
    N ⊔ P.subgroupOf A = ⊤ ∧
      N ⊓ P.subgroupOf A = lower.subgroupOf A ∧
      N ⊓ P.subgroupOf A < N ∧
      Subgroup.centralizer (N : Set A) ≤ P.subgroupOf A := by
  exact E6O8OriginalSupplementR44.original_pair_geometry j c rho b hj hc hb chi
    (regularLevi.map SemidirectProduct.inl) lower P SemidirectProduct.rightHom
    hregularP
    (E6O8OriginalPairWordsR44.regular_kernel_from_lang (j := j) (rho := rho)
      regularLevi hfactor)
    (E6O8OriginalPairWordsR44.original_pair_words_lift j c rho b hj hc hb chi P
      gammaWord fieldWord hgamma hfield himage)
    hintersection hproper hCP

end Feit.E6O8OriginalPairGeometryR44
