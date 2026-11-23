import Feit.EvenDOriginalEigenWeightsR49

/-! Original one-graph construction, even_d_levi lines202--207. The SAME
torus coefficient of zF is shown to lie in the fixed-coordinate torus;
the precise universal Lang input on that torus then removes it without
changing the graph symmetry. The actual rational plane/torus realization,
Frobenius dictionary and connected-torus Lang applicability remain source
obligations. No orthogonal decomposition or Lang theory is reconstructed.
The conjugation orientation is explicitly t^-1 (zF) t. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGraphTorusCorrectionR50

theorem original_graph_fixed_torus
    {K T : Type*} [Field K] [CharP K 2] [CommGroup T]
    (coordinate : T →* Kˣ) (gamma : MulAut T)
    (hfirst : ∀ t, coordinate (gamma t)=(coordinate t)⁻¹)
    (hrest : ∀ t, coordinate t=1 → gamma t=t) :
    ∀ t, gamma t=t ↔ coordinate t=1 := by
  intro t
  constructor
  · intro ht
    have hi : (coordinate t)⁻¹=coordinate t := by rw [←hfirst,ht]
    have hp : coordinate t*coordinate t=1 := by
      calc
        coordinate t*coordinate t=coordinate t*(coordinate t)⁻¹ :=
          congrArg (fun u => coordinate t*u) hi.symm
        _=1 := mul_inv_cancel _
    have hs : (coordinate t : K)^2=1 := by
      simpa only [pow_two,Units.val_mul,Units.val_one] using
        congrArg (fun u : Kˣ => (u : K)) hp
    apply Units.ext
    rcases sq_eq_one_iff.mp hs with h | h
    · exact h
    · simpa only [CharTwo.neg_eq,Units.val_one] using h
  · exact hrest t

theorem original_fixed_torus_lang_correction
    {K T A : Type*} [Field K] [CharP K 2] [CommGroup T] [Group A]
    (coordinate : T →* Kˣ) (gamma phi : MulAut T)
    (hfirst : ∀ t, coordinate (gamma t)=(coordinate t)⁻¹)
    (hrest : ∀ t, coordinate t=1 → gamma t=t)
    (iota : T →* A) (hiota : Function.Injective iota)
    (j F : A)
    (hgraph : ∀ t, j*iota t*j⁻¹=iota (gamma t))
    (hF : ∀ t, F*iota t=iota (phi t)*F)
    (hFj : F*j=j*F)
    (hLang : ∀ u : coordinate.ker, ∃ t : coordinate.ker,
      (t : T)⁻¹*phi (t : T)=(u : T))
    (z : T) (hcommute : (iota z*F)*j=j*(iota z*F)) :
    coordinate z=1 ∧ ∃ t : coordinate.ker,
      (t : T)⁻¹*phi (t : T)=z⁻¹ ∧
      (iota (t : T))⁻¹*(iota z*F)*iota (t : T)=F ∧
      (iota (t : T))⁻¹*j*iota (t : T)=j := by
  have hzj : iota z*j=j*iota z := by
    apply mul_right_cancel (b := F)
    calc
      iota z*j*F=iota z*(j*F) := by group
      _=iota z*(F*j) := by rw [hFj]
      _=(iota z*F)*j := by group
      _=j*(iota z*F) := hcommute
      _=(j*iota z)*F := by group
  have hzfixed : gamma z=z := by
    apply hiota
    rw [←hgraph,←hzj]
    group
  have hz : coordinate z=1 :=
    (original_graph_fixed_torus coordinate gamma hfirst hrest z).mp hzfixed
  have hzinv : z⁻¹∈coordinate.ker := by
    change coordinate (z⁻¹)=1
    rw [map_inv,hz,inv_one]
  obtain ⟨t,ht⟩ := hLang ⟨z⁻¹,hzinv⟩
  have htfix : gamma (t : T)=(t : T) := hrest t t.property
  have htj : j*iota (t : T)=iota (t : T)*j := by
    have hh := hgraph (t : T)
    rw [htfix] at hh
    calc
      j*iota (t : T)=(j*iota (t : T)*j⁻¹)*j := by group
      _=iota (t : T)*j := by rw [hh]
  have hcancel : (t : T)⁻¹*z*phi (t : T)=1 := by
    calc
      (t : T)⁻¹*z*phi (t : T)=z*((t : T)⁻¹*phi (t : T)) := by ac_rfl
      _=z*z⁻¹ := by rw [ht]
      _=1 := mul_inv_cancel _
  refine ⟨hz,t,ht,?_,?_⟩
  · calc
      (iota (t : T))⁻¹*(iota z*F)*iota (t : T)=
          ((iota (t : T))⁻¹*iota z)*(F*iota (t : T)) := by group
      _=((iota (t : T))⁻¹*iota z)*(iota (phi (t : T))*F) := by rw [hF]
      _=iota ((t : T)⁻¹*z*phi (t : T))*F := by
        simp only [map_mul,map_inv,mul_assoc]
      _=F := by rw [hcancel,map_one,one_mul]
  · rw [mul_assoc,htj]
    group

#check original_graph_fixed_torus
#check original_fixed_torus_lang_correction
end Feit.EvenDOriginalGraphTorusCorrectionR50
