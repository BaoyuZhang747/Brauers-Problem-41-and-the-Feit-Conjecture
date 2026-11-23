import Feit.EvenDOriginalCyclicSymmetryR50

/-! Same original graph-class endpoint with its actual cyclic parameter
action constructed internally. No arbitrary H, generator/cardinality or
fixed-space nontriviality/nondegeneracy input remains. The selected rational
symmetry has exact order2. Original natural-model/odd semisimple order and
the later rational torus/dual action bindings remain explicit. -/
noncomputable section
set_option Elab.async false
open scoped Matrix BigOperators
namespace Feit.EvenDOriginalGraphCyclicSymmetryR50
open EvenDOriginalGraphRationalOneSpaceR49 EvenDOriginalAveragedSymmetryR49
  EvenDOriginalCyclicSymmetryR50

theorem original_graph_class_cyclic_odd_symmetry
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
    (B : (J → F) →ₗ[F] (J → F) →ₗ[F] F)
    (Q : (J → F) → F) (hQ0 : Q 0=0)
    (hpolar : ∀ x y, Q (x+y)=Q x+Q y+B x y)
    (halternating : ∀ v, B v v=0)
    (hquadratic : ∀ (v x : J → F) (c : F),
      Q (x+c • v)=Q x+c^2*Q v+c*B x v)
    (hodd : Odd (orderOf rationalAction))
    (hpreserve : ∀ x y, B (rationalAction x) (rationalAction y)=B x y)
    (hambient : ∀ v : J → F, v≠0 → ∃ x : J → F, B x v≠0)
    (symmetryDickson : ((J → F) ≃ₗ[F] (J → F)) → ZMod 2)
    (hrank : ∀ g, (∀ x, Q (g x)=Q x) → symmetryDickson g=
      (Module.finrank F (LinearMap.range (g.toLinearMap-LinearMap.id)) : ZMod 2)) :
    ∃ v : oneSpace rationalAction, Q v≠0 ∧ ∃ j : (J → F) ≃ₗ[F] (J → F),
      (∀ x, j x=x+(B x v / Q v) • (v : J → F)) ∧
      Function.Involutive j ∧ (∀ x, Q (j x)=Q x) ∧
      (∀ x, j (rationalAction x)=rationalAction (j x)) ∧
      Module.finrank F (LinearMap.range (j.toLinearMap-LinearMap.id))=1 ∧
      symmetryDickson j=1 ∧ orderOf j=2 := by
  letI : Nontrivial (oneSpace rationalAction) :=
    original_graph_class_rational_one_space dickson s j hj T hsT isMaxTorusC hT
      hmax_image hconjugate_tori coordinate hnormalizer hclass embedding A
      geometricAction basisVector hbasis hdiagonal hgeometricMatrix
      rationalAction hrationalMatrix
  exact original_cyclic_rational_odd_symmetry B Q hQ0 hpolar halternating
    hquadratic rationalAction hodd hpreserve hambient symmetryDickson hrank

#check original_graph_class_cyclic_odd_symmetry
end Feit.EvenDOriginalGraphCyclicSymmetryR50
