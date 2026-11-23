import Feit.EvenDOriginalInnerSeriesNormalizerR50

/-! Original D4 selection of the SAME rational pair lift y=n*g. Start with
an initial rational g moving the actual algebraic Levi back to itself and
the ambient rational conjugacy of its dual parameter. Full geometric
centralizer equality forces the conjugator to normalize that SAME Levi.
Surjectivity of the actual primal normalizer quotient and its duality then
select n. Two ordinary-series covariance steps give pair membership.
No pair-lift outcome, chosen correcting element, or global homomorphism of
chosen dual isogeny representatives is assumed. The normalized quotient
hom uses inversion after Ruhstorfer's printed anti-isomorphism; its exact
representative action is a precise published input. Actual original Levi,
initial g, dual point/Frobenius and quotient applications stay explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalPairLiftR50
open E6O7AlgebraicSeriesPairR45

private theorem map_point_centralizer
    {T : Type} [Group T] (a : MulAut T) (s : T) :
    (Subgroup.centralizer ({s} : Set T)).map a.toMonoidHom=
      Subgroup.centralizer ({a s} : Set T) := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change a u*a s=a s*a u
    simpa only [map_mul] using congrArg a (Subgroup.mem_centralizer_singleton_iff.mp hu)
  · intro ht
    refine ⟨a.symm t,?_,a.apply_symm_apply t⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply a.injective
    simp only [map_mul,MulEquiv.apply_symm_apply]
    exact Subgroup.mem_centralizer_singleton_iff.mp ht

/-- The full GEOMETRIC point centralizer, not the finite subgroup
normalizer, forces the original rational conjugator into its normalizer. -/
theorem original_dual_conjugator_normalizes
    {T D : Type} [Group T] [Group D]
    (i : D →* T) (Mstar : Subgroup T) (s : T)
    (hMstar : Mstar=Subgroup.centralizer ({s} : Set T))
    (a : MulAut T) (hLevi : Mstar.map a.toMonoidHom=Mstar)
    (d : D) (hclass : a s=i d*s*(i d)⁻¹) :
    i d∈Subgroup.normalizer (Mstar : Set T) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  calc
    Mstar.map (MulAut.conj (i d)).toMonoidHom =
        Subgroup.centralizer ({i d*s*(i d)⁻¹} : Set T) := by
      rw [hMstar]
      exact map_point_centralizer (MulAut.conj (i d)) s
    _ = Subgroup.centralizer ({a s} : Set T) := by rw [hclass]
    _ = Mstar.map a.toMonoidHom := by rw [hMstar,map_point_centralizer]
    _ = Mstar := hLevi

variable {S X T D Q Qstar : Type} [Group S] [Group T] [Group D]
  [Group Q] [Group Qstar] [MulAction (MulAut S) X]
  (x : X) (M : Subgroup S)
  (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)

/-- Actual rational normalizer of the algebraic-Levi label. -/
abbrev primalNormalizer : Subgroup S :=
  (MulAction.stabilizer (MulAut S) x).comap (MulAut.conj : S →* MulAut S)

/-- Choose the original n from quotient duality and obtain y=n*g preserving
both the algebraic Levi and its SAME whole ordinary series. -/
theorem exists_original_pair_lift
    (i : D →* T) (Mstar : Subgroup T) (s : T)
    (hMstar : Mstar=Subgroup.centralizer ({s} : Set T))
    (Fstar : T →* T)
    (rationalSeries : T → Set (Irr M))
    (dualAction : MulAction.stabilizer (MulAut S) x → MulAut T)
    (hcovariance : ∀ a t chi, chi∈rationalSeries t ↔
      Irr.automorphism (lower a) chi∈rationalSeries (dualAction a t))
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := S) x →* Q) (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (Mstar : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ n : primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (Mstar : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : Mstar, Fstar (l : T)=(l : T) ∧
        ∀ t∈Mstar, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (phi : MulAut S) (g : S)
    (hg : MulAut.conj g*phi∈MulAction.stabilizer (MulAut S) x)
    (hdualLevi : Mstar.map (dualAction ⟨MulAut.conj g*phi,hg⟩).toMonoidHom=Mstar)
    (hclass : ∃ d : D, dualAction ⟨MulAut.conj g*phi,hg⟩ s=i d*s*(i d)⁻¹) :
    ∃ n : primalNormalizer (S := S) x,
      MulAut.conj ((n : S)*g)*phi∈pairStabilizer x lower (rationalSeries s) := by
  let a : MulAction.stabilizer (MulAut S) x := ⟨MulAut.conj g*phi,hg⟩
  obtain ⟨d,hd⟩ := hclass
  have hdN := original_dual_conjugator_normalizes i Mstar s hMstar
    (dualAction a) hdualLevi d hd
  let dinv : ((Subgroup.normalizer (Mstar : Set T)).comap i) :=
    (⟨d,hdN⟩ : ((Subgroup.normalizer (Mstar : Set T)).comap i))⁻¹
  obtain ⟨n,hn⟩ := hq (duality.symm (qstar dinv))
  have hqeq : duality (q n)=qstar dinv := by rw [hn,duality.apply_symm_apply]
  obtain ⟨l,hlF,hl⟩ := hrepresentative n dinv hqeq
  have hsM : s∈Mstar := by
    rw [hMstar]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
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

#check original_dual_conjugator_normalizes
#check exists_original_pair_lift
end Feit.EvenDOriginalPairLiftR50
