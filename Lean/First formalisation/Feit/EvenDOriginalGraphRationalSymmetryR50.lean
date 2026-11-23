import Feit.EvenDOriginalGraphRationalOneSpaceR49

/-! The original graph-class hypothesis now constructs a rational odd
symmetry on the SAME natural matrix representation. The geometric fixed
vector, rational nontriviality and fixed-space nondegeneracy are all
derived internally by retained producers. Universal natural-model,
quadratic and cyclic dictionaries remain explicit; no full orthogonal
block classification, original torus/dual-action or whole conclusion is
asserted by this connection. -/
noncomputable section
set_option Elab.async false
open scoped Matrix
open scoped BigOperators
namespace Feit.EvenDOriginalGraphRationalSymmetryR50
open EvenDOriginalGraphRationalOneSpaceR49 EvenDOriginalAveragedSymmetryR49

theorem original_graph_class_rational_odd_symmetry
    {O D K I : Type*} [Group O] [Group D] [Field K] [CharP K 2]
    [Fintype I] [Nonempty I]
    (dickson : O →* D) (s j : O) (hj : dickson j≠1)
    (T : Subgroup O) (hsT : s∈T)
    (isMaxTorusC : Subgroup O → Prop) (hT : isMaxTorusC T)
    (hmax_image : ∀ c∈Subgroup.centralizer ({s} : Set O),
      isMaxTorusC (T.map (MulAut.conj c).toMonoidHom))
    (hconjugate_tori : ∀ A B : Subgroup O, isMaxTorusC A → isMaxTorusC B →
      ∃ y : (Subgroup.centralizer ({s} : Set O) ⊓ dickson.ker : Subgroup O),
        A.map (MulAut.conj (y : O)).toMonoidHom=B)
    (coordinate : O → I → Kˣ)
    (hnormalizer : ∀ n : O, T.map (MulAut.conj n).toMonoidHom=T →
      ∃ e : Equiv.Perm I, ∃ flip : I → Bool,
        (∀ t∈T, ∀ i, coordinate (n*t*n⁻¹) (e i)=
          if flip i then (coordinate t i)⁻¹ else coordinate t i) ∧
        ((∏ i, (if flip i then -1 else 1 : ℤ)) = -1 ↔ dickson n≠1))
    (hclass : ∃ g : dickson.ker, j*s*j⁻¹=(g : O)*s*(g : O)⁻¹)
    {F J : Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
    (embedding : F →+* K) (A : Matrix J J F)
    (geometricAction : (J → K) →ₗ[K] (J → K))
    (basisVector : I → (J → K)) (hbasis : ∀ i, basisVector i≠0)
    (hdiagonal : ∀ i, geometricAction (basisVector i)=
      (coordinate s i : K) • basisVector i)
    (hgeometricMatrix : ∀ v : J → K,
      geometricAction v=embedding.mapMatrix A *ᵥ v)
    (rationalAction : (J → F) ≃ₗ[F] (J → F))
    (hrationalMatrix : ∀ v : J → F, rationalAction v=A *ᵥ v)
    {H : Type*} [Group H] [Fintype H]
    (B : (J → F) →ₗ[F] (J → F) →ₗ[F] F)
    (Q : (J → F) → F) (hQ0 : Q 0=0)
    (hpolar : ∀ x y, Q (x+y)=Q x+Q y+B x y)
    (halternating : ∀ v, B v v=0)
    (hquadratic : ∀ (v x : J → F) (c : F),
      Q (x+c • v)=Q x+c^2*Q v+c*B x v)
    (rho : H →* ((J → F) ≃ₗ[F] (J → F)))
    (horder : (Fintype.card H : F)≠0)
    (hpreserve : ∀ h x y, B (rho h x) (rho h y)=B x y)
    (hambient : ∀ v : J → F, v≠0 → ∃ x : J → F, B x v≠0)
    (generator : H) (hgenerator : rho generator=rationalAction)
    (hpowers : ∀ h : H, ∃ k : ℕ, rho h=rationalAction^k)
    (symmetryDickson : ((J → F) ≃ₗ[F] (J → F)) → ZMod 2)
    (hrank : ∀ g, (∀ x, Q (g x)=Q x) → symmetryDickson g=
      (Module.finrank F (LinearMap.range (g.toLinearMap-LinearMap.id)) : ZMod 2)) :
    ∃ v : oneSpace rationalAction, Q v≠0 ∧ ∃ j : (J → F) ≃ₗ[F] (J → F),
      (∀ x, j x=x+(B x v / Q v) • (v : J → F)) ∧
      Function.Involutive j ∧ (∀ x, Q (j x)=Q x) ∧
      (∀ x, j (rationalAction x)=rationalAction (j x)) ∧
      Module.finrank F (LinearMap.range (j.toLinearMap-LinearMap.id))=1 ∧
      symmetryDickson j=1 := by
  letI : Nontrivial (oneSpace rationalAction) :=
    original_graph_class_rational_one_space dickson s j hj T hsT isMaxTorusC hT
      hmax_image hconjugate_tori coordinate hnormalizer hclass embedding A
      geometricAction basisVector hbasis hdiagonal hgeometricMatrix
      rationalAction hrationalMatrix
  exact original_averaged_rational_odd_symmetry B Q hQ0 hpolar halternating
    hquadratic rho horder hpreserve hambient rationalAction generator
    hgenerator hpowers symmetryDickson hrank

#check original_graph_class_rational_odd_symmetry
end Feit.EvenDOriginalGraphRationalSymmetryR50
