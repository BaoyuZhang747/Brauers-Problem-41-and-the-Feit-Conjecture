import Feit.EvenDOriginalSignedStabilizerR49
import Feit.EvenDOriginalGraphObstructionR49

/-! Original D1(iii) through the same torus normalizer. The standard
connected-centralizer maximal-torus conjugacy dictionary supplies a
correcting element; its product with the original graph-class transporter
is constructed here. The signed normalizer dictionary then feeds the
checked finite eigenweight argument. No orthogonal block factorization,
corrected transporter, or 1-eigenvalue outcome is assumed.
Actual connected-centralizer/torus/signed-coordinate source application
remains explicit, and whole even-D promotion stays held. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.EvenDOriginalGraphSignedR49
open EvenDOriginalSignedStabilizerR49

theorem original_graph_class_has_one_from_torus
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
    (hclass : ∃ g : dickson.ker, j*s*j⁻¹=(g : O)*s*(g : O)⁻¹) :
    ∃ i, coordinate s i=1 := by
  classical
  obtain ⟨g,hg⟩ := hclass
  let c : O := (g : O)⁻¹*j
  have hc : c*s*c⁻¹=s := by
    calc
      _=(g : O)⁻¹*(j*s*j⁻¹)*(g : O) := by dsimp [c];group
      _=s := by rw [hg];group
  have hcC : c∈Subgroup.centralizer ({s} : Set O) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hc)
  obtain ⟨y,hy⟩ := hconjugate_tori
    (T.map (MulAut.conj c).toMonoidHom) T (hmax_image c hcC) hT
  let n : O := (y : O)*c
  have hnC : n∈Subgroup.centralizer ({s} : Set O) :=
    (Subgroup.centralizer ({s} : Set O)).mul_mem y.property.1 hcC
  have hnT : T.map (MulAut.conj n).toMonoidHom=T := by
    have hm : (MulAut.conj n).toMonoidHom=
        (MulAut.conj (y : O)).toMonoidHom.comp (MulAut.conj c).toMonoidHom := by
      ext x
      change n*x*n⁻¹=(y : O)*(c*x*c⁻¹)*(y : O)⁻¹
      dsimp [n]
      group
    rw [hm,←Subgroup.map_map]
    exact hy
  have hnodd : dickson n≠1 := by
    have hg1 : dickson (g : O)=1 := g.property
    have hy1 : dickson (y : O)=1 := y.property.2
    simpa only [n,c,map_mul,map_inv,hg1,hy1,inv_one,one_mul] using hj
  have hns : n*s*n⁻¹=s := mul_inv_eq_iff_eq_mul.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp hnC)
  obtain ⟨e,flip,hcoordinates,hsign⟩ := hnormalizer n hnT
  apply original_odd_signed_stabilizer_has_one (coordinate s) e flip
  · intro i
    simpa only [hns] using hcoordinates s hsT i
  · exact hsign.mpr hnodd

#check original_graph_class_has_one_from_torus
end Feit.EvenDOriginalGraphSignedR49
