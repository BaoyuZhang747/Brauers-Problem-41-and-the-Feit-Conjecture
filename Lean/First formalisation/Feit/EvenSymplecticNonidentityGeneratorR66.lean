import Feit.HigherBSingletonSymplecticFieldR57
import Feit.EvenDOriginalCyclicLeviActorR50
import Feit.CyclicCharacterStabilizerR12
import Mathlib.FieldTheory.Finite.Basic

/-! The actual split symplectic matrix group in characteristic two and its
coefficient Frobenius select the generator of the GIVEN character's field
stabilizer. The original rational fixed-point, algebraic-Levi, full dual
centralizer, normalizer-quotient and ordinary-series dictionaries are retained.
The established CharacterRoot constructs the lift, correction and rational
conjugator. The final actor is the full stabilizer of the SAME chi.

This is the nonidentity-series corrected-generator step of
manuscript/parts/even_symplectic.tex89-186. The direct chi-generator route uses
the stated construction for every series-stabilizing positive field morphism;
chi fixedness and ambient covariance/partition derive the needed class
stability inside the retained CharacterRoot. No selected lift, pair-membership,
corrected root/order, beta invariance or full chi actor is supplied.

The matrix model has one standard 2n alternating block and one empty block.
Its characteristic-two B_n/C_n identification is on finite rational points,
not a scheme isomorphism. Original interpretation of the explicit dictionaries
is still required. Properness, the compact-support action/trace application,
and the final matched-pair relation are not concluded here. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7

abbrev symplecticGroup (K : Type) [Field K] (n : ℕ) :=
  HigherBSingletonDualSymplecticR56.symplectic K n 0

def fieldGenerator (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) :
    MulAut (symplecticGroup K n) :=
  HigherBSingletonSymplecticFieldR57.fieldAction K n 0 (frobeniusEquiv K 2)

private theorem power_square {S G : Type*} [Group S] [Group G]
    (e : S →* G) (a : MulAut S) (frob : MulAut G)
    (h : ∀ v, e (a v)=frob (e v)) (k : ℕ) :
    ∀ v, e ((a^k) v)=(frob^k) (e v) := by
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    simp only [pow_succ, MulAut.mul_apply, ih, h]

/-- SAME original nonidentity-series data, with the chi field generator and
corrected full actor derived rather than assumed. The structural recognition
hypotheses concern all automorphisms of the literal matrix group. -/
theorem original_given_corrected_generator
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (n f : ℕ) (hn : 3≤n) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K n)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K n),
      ∃ v : symplecticGroup K n, ∃ z : Subgroup.zpowers (fieldGenerator K n),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K n),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1)
    {G : Type*} [Group G]
    {X T D Q Qstar : Type} [Group T] [Group D] [Group Q] [Group Qstar]
    [MulAction (MulAut (symplecticGroup K n)) X]
    (x : X) (M : Subgroup (symplecticGroup K n))
    (lower : MulAction.stabilizer (MulAut (symplecticGroup K n)) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T) (hs : s≠1)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr (symplecticGroup K n)))
    (rationalSeries : T → Set (Irr M))
    (phiStar : MulAut T) (chi : Irr (symplecticGroup K n))
    (hchi : chi∈globalSeries s)
    (hfieldCovariance : ∀ k t psi, psi∈globalSeries t ↔
      Irr.automorphism (fieldGenerator K n ^ k) psi∈globalSeries ((phiStar^k) t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : ∀ k, dualLevi ((fieldGenerator K n ^ k) • x)=
      (dualLevi x).map (phiStar^k).toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ v : symplecticGroup K n, a=MulAut.conj v • b)
    (dualAction : MulAction.stabilizer (MulAut (symplecticGroup K n)) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := symplecticGroup K n) x →* Q)
    (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ v : primalNormalizer (S := symplecticGroup K n) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q v)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (v : symplecticGroup K n),v.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := symplecticGroup K n) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : symplecticGroup K n)∈
        MulAction.stabilizer (MulAut (symplecticGroup K n)) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : symplecticGroup K n),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (frob : MulAut G) (e : symplecticGroup K n →* G)
    (he : Function.Injective e)
    (hfixed : ∀ g : G, (frob^f) g=g ↔ ∃ v : symplecticGroup K n, e v=g)
    (hphi : ∀ v : symplecticGroup K n, e (fieldGenerator K n v)=frob (e v))
    (primalLevi : X → Subgroup G)
    (hLevi : ∀ v : symplecticGroup K n, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ k (y : symplecticGroup K n),
      primalLevi ((MulAut.conj y*fieldGenerator K n ^ k) • x)=
        (primalLevi x).map (MulAut.conj (e y)*frob^k).toMonoidHom)
    (hFstable : (primalLevi x).map (frob^f).toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) (frob^f) hFstable v))
    (hLangRoot : ∀ k, 0<k → Function.Surjective (fun v : G => v⁻¹*(frob^k) v)) :
    let a := fieldGenerator K n
    let d := orderOf a / Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi)
    let r := Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi)
    0<d ∧ d*r=f ∧
    ∃ y : symplecticGroup K n,
      MulAut.conj y*a^d∈pairStabilizer x lower (rationalSeries s) ∧
    ∃ (l : M) (u : symplecticGroup K n),
      MulAut.conj ((l : symplecticGroup K n)*y)*a^d∈pairStabilizer x lower (rationalSeries s) ∧
      orderedNorm (frob^d) (e (l : symplecticGroup K n)*e y) r=1 ∧
      (element G (e (l : symplecticGroup K n)*e y) (frob^d))^r=element G 1 (frob^f) ∧
      u*((a^d) u)⁻¹=(l : symplecticGroup K n)*y ∧
      MulAut.conj u*a^d*(MulAut.conj u)⁻¹=MulAut.conj ((l : symplecticGroup K n)*y)*a^d ∧
      orderOf (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)=r ∧
      Irr.automorphism (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) chi=chi ∧
      ∃ b : MulAut M,
        (∀ m : M, (b m : symplecticGroup K n)=
          (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) m) ∧
        (∀ z : Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d),
          z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1) ∧
        ((MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range ⊔
          Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)=
            automorphisms chi) := by
  classical
  intro a d r
  letI : Finite (MulAut (symplecticGroup K n)) :=
    Finite.of_injective
      (fun v : MulAut (symplecticGroup K n) => (v : symplecticGroup K n → symplecticGroup K n))
      DFunLike.coe_injective
  obtain ⟨hdpos,hSelected,horder,hchiFixed⟩ :=
    CyclicCharacterStabilizerR12.selected_data a chi
  have hrdiv : r ∣ orderOf a := by
    change Nat.card (CyclicCharacterStabilizerR12.stabilizer a chi) ∣ orderOf a
    rw [← Nat.card_zpowers a]
    exact Subgroup.card_subgroup_dvd_card _
  have hdr : d*r=f := (Nat.div_mul_cancel hrdiv).trans hFieldOrder
  have hroot : (frob^d)^r=frob^f := by rw [← pow_mul, hdr]
  have houterSelected : ∀ z : Subgroup.zpowers (a^d),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1 := by
    intro z hz
    have hle : Subgroup.zpowers (a^d) ≤ Subgroup.zpowers a :=
      Subgroup.zpowers_le.mpr ((Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers a) d)
    have hzero := hOuter ⟨z.val,hle z.property⟩ hz
    apply Subtype.ext
    exact congrArg
      (fun w : Subgroup.zpowers a => (w : MulAut (symplecticGroup K n))) hzero
  obtain ⟨y,hy,l,u,hpair,hnorm,hfixedl,hpower,hu,hconj,horderCorrected,
    b,hb,houterCorrected,himage,hcharacters⟩ :=
    EvenDOriginalCharacterRootR50.exists_original_character_root
      x M lower dualLevi i s hcentral globalSeries rationalSeries (a^d) (phiStar^d) chi
      hchi hchiFixed (hfieldCovariance d) hpartition (hdual d) hclasses dualAction
      hdualNormalizer hglobalCovariance hcovariance Fstar hrational q hq qstar duality
      hrepresentative hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty
      hLowerPartition (frob^f) (frob^d) r hroot e he hfixed (power_square e a frob hphi d)
      primalLevi hLevi (hLeviAction d) hFstable hLangLevi (hLangRoot d hdpos) houterSelected
  have hsigma : Irr.automorphism (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) chi=chi :=
    (hcharacters chi).trans hchiFixed
  have hfull := EvenDOriginalCyclicLeviActorR50.corrected_cyclic_full
    (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)
    (Subgroup.zpowers a).subtype chi hAut (a^d) hSelected u hconj
  have hsame :
      (MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range ⊔
        Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d)=
          automorphisms chi := by
    apply le_antisymm
    · exact sup_le (inner_le_automorphisms chi) (Subgroup.zpowers_le.mpr hsigma)
    · intro v hv
      obtain ⟨m,z,hvform⟩ := hfull ⟨v,hv⟩
      change v=MulAut.conj m*(z : MulAut (symplecticGroup K n)) at hvform
      rw [hvform]
      have hleft :
          (MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range ≤
            (MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range ⊔
              Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) := le_sup_left
      have hright :
          Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) ≤
            (MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range ⊔
              Subgroup.zpowers (MulAut.conj ((l : symplecticGroup K n)*y)*a^d) := le_sup_right
      exact Subgroup.mul_mem _ (hleft ⟨m,rfl⟩) (hright z.property)
  exact ⟨hdpos,hdr,y,hy,l,u,hpair,hnorm,hpower,hu,hconj,
    horderCorrected.trans horder,hsigma,b,hb,houterCorrected,hsame⟩

end Feit.EvenSymplecticNonidentityGeneratorR66
