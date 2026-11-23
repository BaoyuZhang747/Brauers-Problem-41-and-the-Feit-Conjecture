import Feit.EvenDOriginalInnerSeriesNormalizerR50
import Feit.EvenDOriginalSeriesRootR49

/-! Original D3/D4-to-D5 connection on the SAME finite S, rational Levi M,
algebraic-Levi label, parameter s and candidate y. The exact inner kernel is
constructed by the dual-normalizer proof. Class preservation is derived
from nonempty ordinary-series partition/covariance and the literal quotient
representative square; it is not a source outcome. Whole-series membership of y*phi
is derived from universal covariance and an actual rational dual-conjugacy
square. The retained SeriesRoot then constructs the ordered correction,
rational conjugator and same original actor. No hinner, hlift, norm, chosen
correction, order or actor outcome is assumed. Selecting the original
geometric lift and its dual square, plus rational/source applicability,
remain explicit; this is not a whole one-graph/D4 promotion. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalDualSeriesRootR50
open E6O7AlgebraicSeriesPairR45 EvenDOriginalInnerSeriesNormalizerR50
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7

theorem exists_original_dual_series_root
    {G : Type*} {S : Type} [Group G] [Group S] [Finite S]
    (F f : MulAut G) (r : ℕ) (hroot : f^r=F)
    (e : S →* G) (he : Function.Injective e)
    (hfixed : ∀ g : G, F g=g ↔ ∃ s : S, e s=g)
    (phi : MulAut S) (hphi : ∀ s : S, e (phi s)=f (e s))
    (M : Subgroup S) (L : Subgroup G)
    (hLevi : ∀ s : S, e s∈L ↔ s∈M)
    {X D T Q Qstar : Type} [MulAction (MulAut S) X]
    [Group D] [Group T] [Group Q] [Group Qstar]
    (x : X) (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
    (rationalSeries : T → Set (Irr M)) (s : T)
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : S)∈MulAction.stabilizer (MulAut S) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : S),hLeviInner m⟩=MulAut.conj m)
    (q : innerPair x M lower (rationalSeries s) →* Q)
    (hq : q.ker=M.comap (innerPair x M lower (rationalSeries s)).subtype)
    (i : D →* T) (Mstar : Subgroup D)
    (qstar : D →* Qstar) (hqstar : qstar.ker=Mstar)
    (dualQuotient : Q →* Qstar) (hfaithful : Function.Injective dualQuotient)
    (hcentral : (Subgroup.centralizer ({s} : Set T)).comap i ≤ Mstar)
    (Fstar : T →* T)
    (dualAction : MulAction.stabilizer (MulAut S) x → T → T)
    (hcovariance : ∀ a t chi, chi∈rationalSeries t ↔
      Irr.automorphism (lower a) chi∈rationalSeries (dualAction a t))
    (hnonempty : ∃ chi, chi∈rationalSeries s)
    (hpartition : ∀ d : D,
      (∃ chi, chi∈rationalSeries (i d*s*(i d)⁻¹) ∧ chi∈rationalSeries s) →
        ∃ l : Mstar, i d*s*(i d)⁻¹=i l.val*s*(i l.val)⁻¹)
    (hrepresentative : ∀ n : innerPair x M lower (rationalSeries s),
      ∀ hn : MulAut.conj (n : S)∈MulAction.stabilizer (MulAut S) x,
      ∃ d : D, dualQuotient (q n)=qstar d ∧
        dualAction ⟨MulAut.conj (n : S),hn⟩ s=i d*s*(i d)⁻¹)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (y : S)
    (hLeviLift : MulAut.conj y*phi∈MulAction.stabilizer (MulAut S) x)
    (z : T) (hz : Fstar z=z)
    (hdual : dualAction ⟨MulAut.conj y*phi,hLeviLift⟩ s=z*s*z⁻¹)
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
  have htransport (n : innerPair x M lower (rationalSeries s)) :
      ∃ d : D, dualQuotient (q n)=qstar d ∧
        ∃ l : Mstar, i d*s*(i d)⁻¹=i l.val*s*(i l.val)⁻¹ := by
    obtain ⟨hn,hstable⟩ :=
      (mem_pair_iff x lower (rationalSeries s) (MulAut.conj (n : S))).mp n.property
    obtain ⟨d,hd,hdual⟩ := hrepresentative n hn
    obtain ⟨chi,hchi⟩ := hnonempty
    have hs := (hstable chi).mp hchi
    have ht := (hcovariance ⟨MulAut.conj (n : S),hn⟩ s chi).mp hchi
    rw [hdual] at ht
    exact ⟨d,hd,hpartition d ⟨_,ht,hs⟩⟩
  have hinner := original_inner_iff x M lower (rationalSeries s)
    hLeviInner hLowerInner q hq i Mstar s qstar hqstar dualQuotient
    hfaithful hcentral htransport
  have hlift := mem_pair_of_dual_conjugacy x lower Fstar rationalSeries
    dualAction hcovariance hrational s (MulAut.conj y*phi) hLeviLift z hz hdual
  exact EvenDOriginalSeriesRootR49.exists_original_series_root
    F f r hroot e he hfixed phi hphi M L hLevi
    (pairStabilizer x lower (rationalSeries s)) hinner y hlift
    tau FM hsquare hF hLangLevi hLangRoot houter

#check exists_original_dual_series_root
end Feit.EvenDOriginalDualSeriesRootR50
