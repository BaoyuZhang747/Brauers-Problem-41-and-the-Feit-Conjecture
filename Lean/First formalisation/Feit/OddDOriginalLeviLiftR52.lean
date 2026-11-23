import Feit.EvenDOriginalGeometricLiftR50

/-! Original odd-D graph12 lift for the SAME chosen proper Levi.
The geometric centralizer is contained in this Levi, and need not equal it.
The original central-torus argument supplies stability under every corrected
actor fixing the dual parameter. This module transports that established
stability to rational conjugacy of the chosen Levi and to its normalizer.
The ordinary-series parameter conjugator and pair-stabilizer framework are
reused. Rational normalizer duality retains its normalized inverse convention;
no global homomorphism of chosen dual representatives is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalLeviLiftR52
open E6O7AlgebraicSeriesPairR45

/-- Transport the SAME Levi using its original corrected-actor stability. -/
theorem levi_transport_of_corrected_stability
    {T : Type} [Group T] (Mstar : Subgroup T) (a : MulAut T) (d : T)
    (hcorrected : Mstar.map (MulAut.conj d⁻¹*a).toMonoidHom=Mstar) :
    Mstar.map a.toMonoidHom=Mstar.map (MulAut.conj d).toMonoidHom := by
  have hcomp : (MulAut.conj d).toMonoidHom.comp
      (MulAut.conj d⁻¹*a).toMonoidHom=a.toMonoidHom := by
    ext t
    change d*(d⁻¹*a t*(d⁻¹)⁻¹)*d⁻¹=a t
    group
  calc
    Mstar.map a.toMonoidHom =
        (Mstar.map (MulAut.conj d⁻¹*a).toMonoidHom).map
          (MulAut.conj d).toMonoidHom := by rw [Subgroup.map_map,hcomp]
    _ = Mstar.map (MulAut.conj d).toMonoidHom := by rw [hcorrected]

/-- The initial rational lift follows from parameter conjugacy and the
original central-torus stability, without centralizer-Levi equality. -/
theorem exists_original_geometric_lift
    {S X T D : Type} [Group S] [Group T] [Group D]
    [MulAction (MulAut S) X]
    (x : X) (dualLevi : X → Subgroup T)
    (i : D →* T) (series : T → Set (Irr S))
    (phi : MulAut S) (phiStar : MulAut T) (s : T) (chi : Irr S)
    (hchi : chi∈series s) (hfixed : Irr.automorphism phi chi=chi)
    (hcovariance : ∀ t psi, psi∈series t ↔
      Irr.automorphism phi psi∈series (phiStar t))
    (hpartition : ∀ t u, (∃ psi, psi∈series t ∧ psi∈series u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hcorrected : ∀ d : D, phiStar s=i d*s*(i d)⁻¹ →
      (dualLevi x).map (MulAut.conj (i d)⁻¹*phiStar).toMonoidHom=dualLevi x)
    (hdual : dualLevi (phi • x)=(dualLevi x).map phiStar.toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ n : S, a=MulAut.conj n • b) :
    ∃ (d : D) (g : S), phiStar s=i d*s*(i d)⁻¹ ∧
      MulAut.conj g*phi∈MulAction.stabilizer (MulAut S) x := by
  obtain ⟨d,hd⟩ := EvenDOriginalGeometricLiftR50.original_parameter_conjugator
    i series phi phiStar s chi hchi hfixed hcovariance hpartition
  have hLevi : dualLevi (phi • x)=
      (dualLevi x).map (MulAut.conj (i d)).toMonoidHom := by
    rw [hdual]
    exact levi_transport_of_corrected_stability (dualLevi x) phiStar (i d)
      (hcorrected d hd)
  obtain ⟨n,hn⟩ := hclasses (phi • x) x ⟨d,hLevi⟩
  refine ⟨d,n⁻¹,hd,?_⟩
  apply MulAction.mem_stabilizer_iff.mpr
  rw [mul_smul,hn,map_inv,inv_smul_smul]

/-- If both the uncorrected and corrected actors preserve the chosen Levi,
their rational correcting element normalizes that very Levi. -/
theorem original_dual_conjugator_normalizes
    {T : Type} [Group T] (Mstar : Subgroup T) (a : MulAut T) (d : T)
    (hLevi : Mstar.map a.toMonoidHom=Mstar)
    (hcorrected : Mstar.map (MulAut.conj d⁻¹*a).toMonoidHom=Mstar) :
    d∈Subgroup.normalizer (Mstar : Set T) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  exact (levi_transport_of_corrected_stability Mstar a d hcorrected).symm.trans hLevi

variable {S X T D Q Qstar : Type} [Group S] [Group T] [Group D]
  [Group Q] [Group Qstar] [MulAction (MulAut S) X]
  (x : X) (M : Subgroup S)
  (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)

/-- Reuse the same rational quotient-duality selection with the proved
normalizer fact. The only membership input is s in the chosen dual Levi. -/
theorem exists_original_pair_lift
    (i : D →* T) (Mstar : Subgroup T) (s : T) (hsM : s∈Mstar)
    (Fstar : T →* T)
    (rationalSeries : T → Set (Irr M))
    (dualAction : MulAction.stabilizer (MulAut S) x → MulAut T)
    (hcovariance : ∀ a t chi, chi∈rationalSeries t ↔
      Irr.automorphism (lower a) chi∈rationalSeries (dualAction a t))
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : EvenDOriginalPairLiftR50.primalNormalizer (S := S) x →* Q)
    (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (Mstar : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ n : EvenDOriginalPairLiftR50.primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (Mstar : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : Mstar, Fstar (l : T)=(l : T) ∧
        ∀ t∈Mstar, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (phi : MulAut S) (g : S)
    (hg : MulAut.conj g*phi∈MulAction.stabilizer (MulAut S) x)
    (hdualLevi : Mstar.map (dualAction ⟨MulAut.conj g*phi,hg⟩).toMonoidHom=Mstar)
    (hclass : ∃ d : D, dualAction ⟨MulAut.conj g*phi,hg⟩ s=i d*s*(i d)⁻¹)
    (hcorrected : ∀ d : D,
      dualAction ⟨MulAut.conj g*phi,hg⟩ s=i d*s*(i d)⁻¹ →
      Mstar.map (MulAut.conj (i d)⁻¹*dualAction ⟨MulAut.conj g*phi,hg⟩).toMonoidHom=Mstar) :
    ∃ n : EvenDOriginalPairLiftR50.primalNormalizer (S := S) x,
      MulAut.conj ((n : S)*g)*phi∈pairStabilizer x lower (rationalSeries s) := by
  let a : MulAction.stabilizer (MulAut S) x := ⟨MulAut.conj g*phi,hg⟩
  obtain ⟨d,hd⟩ := hclass
  have hdN := original_dual_conjugator_normalizes Mstar (dualAction a) (i d)
    hdualLevi (hcorrected d hd)
  let dinv : ((Subgroup.normalizer (Mstar : Set T)).comap i) :=
    (⟨d,hdN⟩ : ((Subgroup.normalizer (Mstar : Set T)).comap i))⁻¹
  obtain ⟨n,hn⟩ := hq (duality.symm (qstar dinv))
  have hqeq : duality (q n)=qstar dinv := by rw [hn,duality.apply_symm_apply]
  obtain ⟨l,hlF,hl⟩ := hrepresentative n dinv hqeq
  have htM : dualAction a s∈Mstar := by
    rw [←hdualLevi]
    exact ⟨s,hsM,rfl⟩
  let b : MulAction.stabilizer (MulAut S) x := ⟨MulAut.conj (n : S),n.property⟩
  have hcorrect : dualAction b (dualAction a s)=(l : T)*s*(l : T)⁻¹ := by
    have hh := hl (dualAction a s) htM
    change dualAction b (dualAction a s)=
      ((l : T)*i d⁻¹)*(dualAction a s)*(((l : T)*i d⁻¹)⁻¹) at hh
    calc
      _ = ((l : T)*i d⁻¹)*(dualAction a s)*(((l : T)*i d⁻¹)⁻¹) := hh
      _ = (l : T)*s*(l : T)⁻¹ := by
        rw [hd,map_inv]
        group
  have hpair : ((b*a).val)∈pairStabilizer x lower (rationalSeries s) := by
    apply (mem_pair_iff x lower (rationalSeries s) _).mpr
    refine ⟨(b*a).property,?_⟩
    intro chi
    change chi∈rationalSeries s ↔ Irr.automorphism (lower (b*a)) chi∈rationalSeries s
    rw [map_mul,Irr.automorphism_mul]
    have h1 := hcovariance a s chi
    have h2 := hcovariance b (dualAction a s) (Irr.automorphism (lower a) chi)
    rw [hcorrect,hrational (l : T) hlF s] at h2
    exact h1.trans h2
  refine ⟨n,?_⟩
  have hy : MulAut.conj ((n : S)*g)*phi=(b*a).val := by
    change MulAut.conj ((n : S)*g)*phi=MulAut.conj (n : S)*(MulAut.conj g*phi)
    rw [map_mul,mul_assoc]
  rw [hy]
  exact hpair

#check levi_transport_of_corrected_stability
#check exists_original_geometric_lift
#check original_dual_conjugator_normalizes
#check exists_original_pair_lift
end Feit.OddDOriginalLeviLiftR52
