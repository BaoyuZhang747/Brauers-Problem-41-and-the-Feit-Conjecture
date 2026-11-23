import Feit.EvenDOriginalGraphFixedSpaceR49
import Feit.EvenDOriginalOneSpaceDescentR49

/-! Connect the original graph-class hypothesis to nontriviality of the
literal rational 1-eigenspace. Both natural actions are bound to the SAME
rational matrix and scalar embedding. The geometric fixed vector is
constructed internally; no nontrivial fixed-space conclusion is a source
input. Original source/application and whole even-D qualifications remain. -/
noncomputable section
set_option Elab.async false
open scoped Matrix
open scoped BigOperators
namespace Feit.EvenDOriginalGraphRationalOneSpaceR49
open EvenDOriginalGraphFixedSpaceR49 EvenDOriginalOneSpaceDescentR49
  EvenDOriginalAveragedSymmetryR49

theorem original_graph_class_rational_one_space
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
    (hrationalMatrix : ∀ v : J → F, rationalAction v=A *ᵥ v) :
    Nontrivial (oneSpace rationalAction) := by
  obtain ⟨v,hv0,hv⟩ := original_graph_class_has_nonzero_fixed_space
    dickson s j hj T hsT isMaxTorusC hT hmax_image hconjugate_tori
    coordinate hnormalizer hclass geometricAction basisVector hbasis hdiagonal
  apply original_rational_one_space_nontrivial embedding A rationalAction hrationalMatrix
  exact ⟨v,hv0,(hgeometricMatrix v).symm.trans hv⟩

#check original_graph_class_rational_one_space
end Feit.EvenDOriginalGraphRationalOneSpaceR49
