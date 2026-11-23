import Feit.E6O7AlgebraicSeriesPairR45
import Feit.E6O8DualNormalizerR44

/-! Original even-D D3: the inner preimage of the SAME algebraic-Levi /
whole rational-series stabilizer is exactly its rational Levi. The existing
full-dual-centralizer adjustment is reused, not reproved. The precise raw
inputs are actual algebraic-Levi inner action, its literal lower action,
and compatible rational normalizer quotient/series transport (Ruhstorfer
Lemma 2.10, Corollary 2.13, and the proof of Lemma 4.3). Neither the desired
inner-normalizer equality nor a series-preserving corrected lift is input.
The same original rational/dual models still require source application;
no entire one-graph or D4 conclusion is claimed. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalInnerSeriesNormalizerR50
open E6O7AlgebraicSeriesPairR45

variable {S X : Type} [Group S] [MulAction (MulAut S) X]
  (x : X) (M : Subgroup S)
  (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
  (series : Set (Irr M))

/-- Literal inner preimage of the algebraic-Levi / whole-series pair. -/
abbrev innerPair : Subgroup S :=
  (pairStabilizer x lower series).comap (MulAut.conj : S →* MulAut S)

/-- Every rational Levi element fixes its own whole series, by its literal
inner lower action, rather than an assumed pair-membership clause. -/
theorem original_Levi_inner_mem
    (hLevi : ∀ m : M, MulAut.conj (m : S) ∈ MulAction.stabilizer (MulAut S) x)
    (hLower : ∀ m : M, lower ⟨MulAut.conj (m : S),hLevi m⟩=MulAut.conj m)
    (m : M) : MulAut.conj (m : S) ∈ pairStabilizer x lower series := by
  apply (mem_pair_iff x lower series _).mpr
  refine ⟨hLevi m,?_⟩
  intro chi
  have hc : Irr.automorphism (lower ⟨MulAut.conj (m : S),hLevi m⟩) chi=chi := by
    rw [hLower]
    apply (Irr.automorphism_eq_self_iff _ chi).mpr
    intro n
    exact chi.apply_conj n m
  rw [hc]

variable {D T Q Qstar : Type} [Group D] [Group T] [Group Q] [Group Qstar]

/-- The full centralizer kills the dual quotient of each actual inner pair
normalizer. Injective quotient transport then gives the ORIGINAL Levi. -/
theorem original_inner_iff
    (hLevi : ∀ m : M, MulAut.conj (m : S) ∈ MulAction.stabilizer (MulAut S) x)
    (hLower : ∀ m : M, lower ⟨MulAut.conj (m : S),hLevi m⟩=MulAut.conj m)
    (q : innerPair x M lower series →* Q)
    (hq : q.ker=M.comap (innerPair x M lower series).subtype)
    (i : D →* T) (Mstar : Subgroup D) (s : T)
    (qstar : D →* Qstar) (hqstar : qstar.ker=Mstar)
    (dual : Q →* Qstar) (hfaithful : Function.Injective dual)
    (hcentral : (Subgroup.centralizer ({s} : Set T)).comap i ≤ Mstar)
    (htransport : ∀ n : innerPair x M lower series, ∃ d : D,
      dual (q n)=qstar d ∧
        ∃ l : Mstar, i d*s*(i d)⁻¹=i l.val*s*(i l.val)⁻¹) :
    ∀ n : S, MulAut.conj n ∈ pairStabilizer x lower series ↔ n∈M := by
  intro n
  constructor
  · intro hn
    let b : innerPair x M lower series := ⟨n,hn⟩
    obtain ⟨d,hd,hclass⟩ := htransport b
    have hm := E6O8DualNormalizerR44.dual_class_stabilizer_mem i Mstar s hcentral d hclass
    have hqd : qstar d=1 := by
      apply MonoidHom.mem_ker.mp
      rwa [hqstar]
    have hqn : q b=1 := hfaithful (by rw [hd,hqd,map_one])
    have hb : b∈q.ker := MonoidHom.mem_ker.mpr hqn
    rw [hq] at hb
    exact hb
  · intro hn
    exact original_Levi_inner_mem x M lower series hLevi hLower ⟨n,hn⟩

#check original_Levi_inner_mem
#check original_inner_iff
end Feit.EvenDOriginalInnerSeriesNormalizerR50
