import Feit.EvenDOriginalGeometricLiftR50

/-! Original D4 pair lift selected from the SAME ambient character.
Both the initial rational Levi conjugator and the further quotient
correction are constructed internally. Ordinary global-series covariance
is used twice, with the actual normalized dual representatives. The lower
series uses its separate universal covariance and rational-conjugacy law.
No initial g, selected dual conjugator or series-preserving lift is input.
Actual rational Levi/dual models and their published class correspondence
remain precise source applications; no whole even-D promotion. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCharacterPairLiftR50
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50

theorem exists_original_character_pair_lift
    {S X T D Q Qstar : Type} [Group S] [Group T] [Group D]
    [Group Q] [Group Qstar] [MulAction (MulAut S) X]
    (x : X) (M : Subgroup S)
    (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr S)) (rationalSeries : T → Set (Irr M))
    (phi : MulAut S) (phiStar : MulAut T) (chi : Irr S)
    (hchi : chi∈globalSeries s) (hfixed : Irr.automorphism phi chi=chi)
    (hfieldCovariance : ∀ t psi, psi∈globalSeries t ↔
      Irr.automorphism phi psi∈globalSeries (phiStar t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : dualLevi (phi • x)=(dualLevi x).map phiStar.toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ n : S, a=MulAut.conj n • b)
    (dualAction : MulAction.stabilizer (MulAut S) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut S) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := S) x →* Q) (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ n : primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹)) :
    ∃ y : S, MulAut.conj y*phi∈pairStabilizer x lower (rationalSeries s) := by
  obtain ⟨d,g,_,hg⟩ := EvenDOriginalGeometricLiftR50.exists_original_geometric_lift
    x dualLevi i globalSeries phi phiStar s chi hchi hfixed hfieldCovariance
    hpartition hcentral hdual hclasses
  let a : MulAction.stabilizer (MulAut S) x := ⟨MulAut.conj g*phi,hg⟩
  have hchiA : Irr.automorphism a.val chi=chi := by
    change Irr.automorphism (MulAut.conj g*phi) chi=chi
    rw [Irr.automorphism_mul,hfixed]
    apply (Irr.automorphism_eq_self_iff _ chi).mpr
    intro n
    exact chi.apply_conj n g
  have hclass := EvenDOriginalGeometricLiftR50.original_parameter_conjugator
    i globalSeries a.val (dualAction a) s chi hchi hchiA
    (hglobalCovariance a) hpartition
  have hLevi : (dualLevi x).map (dualAction a).toMonoidHom=dualLevi x := by
    have hh := hdualNormalizer a
    rw [MulAction.mem_stabilizer_iff.mp a.property] at hh
    exact hh.symm
  obtain ⟨n,hn⟩ := exists_original_pair_lift x M lower i (dualLevi x) s hcentral
    Fstar rationalSeries dualAction hcovariance hrational q hq qstar duality
    hrepresentative phi g hg hLevi hclass
  exact ⟨(n : S)*g,hn⟩

set_option pp.maxSteps 20000 in
#check exists_original_character_pair_lift
end Feit.EvenDOriginalCharacterPairLiftR50
