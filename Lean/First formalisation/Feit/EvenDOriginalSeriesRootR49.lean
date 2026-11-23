import Feit.EvenDOriginalRationalRootR49
import Feit.EvenDOriginalNormDefectR49
import Feit.EvenDOriginalCorrectedActorR49

/-! Original Case1/D5 caller from the SAME series-preserving lift. Its
ordered-defect membership is derived from the exact inner normalizer, then
Lang constructs one rational correction/conjugator. That same corrected
actor restricts to M, has the original order, remains outer faithful and
has the same inner-cyclic image and character action. K and the actual
rational Levi/series lift and published Lang hypotheses remain precise
original source obligations; no whole one-graph/D4 conclusion is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalSeriesRootR49
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7

theorem exists_original_series_root
    {G : Type*} {S : Type} [Group G] [Group S] [Finite S]
    (F f : MulAut G) (r : ℕ) (hroot : f^r=F)
    (e : S →* G) (he : Function.Injective e)
    (hfixed : ∀ g : G, F g=g ↔ ∃ s : S, e s=g)
    (phi : MulAut S) (hphi : ∀ s : S, e (phi s)=f (e s))
    (M : Subgroup S) (L : Subgroup G)
    (hLevi : ∀ s : S, e s∈L ↔ s∈M)
    (K : Subgroup (MulAut S))
    (hinner : ∀ n : S, MulAut.conj n∈K ↔ n∈M)
    (y : S) (hlift : MulAut.conj y*phi∈K)
    (tau FM : MulAut L)
    (hsquare : ∀ x : L, (tau x).val=(MulAut.conj (e y)*f) x.val)
    (hF : ∀ x : L, (FM x).val=F x.val)
    (hLangLevi : Function.Surjective (fun v : L => v⁻¹*FM v))
    (hLangRoot : Function.Surjective (fun v : G => v⁻¹*f v))
    (houter : ∀ z : Subgroup.zpowers phi,
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1) :
    ∃ (l : M) (u : S),
      orderedNorm f (e (l : S)*e y) r=1 ∧
      F (e (l : S))=e (l : S) ∧
      (element G (e (l : S)*e y) f)^r=element G 1 F ∧
      u*(phi u)⁻¹=(l : S)*y ∧
      MulAut.conj u*phi*(MulAut.conj u)⁻¹=MulAut.conj ((l : S)*y)*phi ∧
      orderOf (MulAut.conj ((l : S)*y)*phi)=orderOf phi ∧
      ∃ b : MulAut M,
        (∀ m : M, (b m : S)=(MulAut.conj ((l : S)*y)*phi) m) ∧
        (∀ z : Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi),
          z.val∈(MulAut.conj : S →* MulAut S).range → z=1) ∧
        ((MulAut.conj : S →* MulAut S).range ⊔
          Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi) =
          (MulAut.conj : S →* MulAut S).range ⊔ Subgroup.zpowers phi) ∧
        ∀ chi : Irr S,
          Irr.automorphism (MulAut.conj ((l : S)*y)*phi) chi =
            Irr.automorphism phi chi := by
  have hpoint (s : S) : F (e s)=e s := (hfixed (e s)).mpr ⟨s,rfl⟩
  have hd := EvenDOriginalNormDefectR49.original_norm_in_Levi
    F f r hroot e he hpoint phi hphi M L hLevi K hinner y hlift
  obtain ⟨l,u,hnorm,hl,hpower,hu,hconj,horder,b,hb⟩ :=
    EvenDOriginalRationalRootR49.exists_original_rational_correction
      F f r hroot e he hfixed phi hphi M L hLevi y tau FM hsquare hF hd.2.2
      hLangLevi hLangRoot
  refine ⟨l,u,hnorm,hl,hpower,hu,hconj,horder,b,hb,?_,?_,?_⟩
  · exact EvenDOriginalCorrectedActorR49.corrected_outer_faithful
      phi (MulAut.conj ((l : S)*y)*phi) u hconj houter
  · exact EvenDOriginalCorrectedActorR49.corrected_inner_cyclic_image phi ((l : S)*y)
  · exact EvenDOriginalCorrectedActorR49.corrected_character_action phi ((l : S)*y)

#check exists_original_series_root
end Feit.EvenDOriginalSeriesRootR49
