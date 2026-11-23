import Feit.SubgroupPowerLangAdjustmentR7

/-! The original one-graph D5 rational correction, on the SAME finite group
and its actual rational Levi. Retained power-Lang and ordered-norm proofs
produce the geometric correction; its rationality puts it in literal M.
The retained rational conjugator is lifted back to S, so the corrected
finite actor has exactly the original root's order and preserves M.
The actual connected Levi/defect membership, positive Frobenius realization
and published Lang applicability remain explicit source obligations. This
is a point-group theorem, not an inverse Frobenius scheme morphism, and does
not by itself discharge D1/D4-D7 or authorize a whole manuscript claim. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalRationalRootR49
open CorrectedAutomorphismNormR6 CorrectedAutomorphismConjugacyR6
open SemidirectFrobeniusRootR7

theorem exists_original_rational_correction
    {G S : Type*} [Group G] [Group S] [Finite S]
    (F f : MulAut G) (r : ℕ) (hroot : f^r=F)
    (e : S →* G) (he : Function.Injective e)
    (hfixed : ∀ g : G, F g=g ↔ ∃ s : S, e s=g)
    (phi : MulAut S) (hphi : ∀ s : S, e (phi s)=f (e s))
    (M : Subgroup S) (L : Subgroup G)
    (hLevi : ∀ s : S, e s∈L ↔ s∈M)
    (y : S) (tau FM : MulAut L)
    (hsquare : ∀ x : L, (tau x).val=(MulAut.conj (e y)*f) x.val)
    (hF : ∀ x : L, (FM x).val=F x.val)
    (hdefect : orderedNorm f (e y) r∈L)
    (hLangLevi : Function.Surjective (fun v : L => v⁻¹*FM v))
    (hLangRoot : Function.Surjective (fun v : G => v⁻¹*f v)) :
    ∃ (l : M) (u : S),
      orderedNorm f (e (l : S)*e y) r=1 ∧
      F (e (l : S))=e (l : S) ∧
      (element G (e (l : S)*e y) f)^r=element G 1 F ∧
      u*(phi u)⁻¹=(l : S)*y ∧
      MulAut.conj u*phi*(MulAut.conj u)⁻¹=MulAut.conj ((l : S)*y)*phi ∧
      orderOf (MulAut.conj ((l : S)*y)*phi)=orderOf phi ∧
      ∃ b : MulAut M, ∀ m : M,
        (b m : S)=(MulAut.conj ((l : S)*y)*phi) m := by
  have hPower := SubgroupPowerLangAdjustmentR7.power_lang
    f F r hroot (e y) L tau FM hsquare hF hdefect hLangLevi
  obtain ⟨l0,u0,_hcancel,hnorm,hproduct,hpower,hu0,huEq,_hsemi,_hconj⟩ :=
    SubgroupNormAdjustmentR7.rational_left_adjustment
      f F r hroot (e y) L tau hsquare hdefect hPower hLangRoot
  have hy : F (e y)=e y := (hfixed (e y)).mpr ⟨y,rfl⟩
  have hl0 : F (l0 : G)=(l0 : G) := by
    apply mul_right_cancel (b := e y)
    simpa only [map_mul,hy] using hproduct
  obtain ⟨lS,hlS⟩ := (hfixed l0).mp hl0
  have hlM : lS∈M := (hLevi lS).mp (by rw [hlS]; exact l0.property)
  let l : M := ⟨lS,hlM⟩
  obtain ⟨u,hu⟩ := (hfixed u0).mp hu0
  have huFinite : u*(phi u)⁻¹=(l : S)*y := by
    apply he
    simpa only [map_mul,map_inv,hphi,hu,l,hlS] using huEq
  have hc : MulAut.conj u*phi*(MulAut.conj u)⁻¹=MulAut.conj ((l : S)*y)*phi := by
    have h := conjugate_corrected phi (1 : S) u
    simpa only [map_one,mul_one,one_mul,huFinite] using h
  have ho : orderOf (MulAut.conj ((l : S)*y)*phi)=orderOf phi := by
    rw [← hc]
    exact (MulAut.conj (MulAut.conj u)).orderOf_eq phi
  let sigma : MulAut S := MulAut.conj ((l : S)*y)*phi
  have hpres (m : M) : sigma m∈M := by
    apply (hLevi (sigma m)).mp
    have hm : e (m : S)∈L := (hLevi m).mpr m.property
    have ht : (tau ⟨e (m : S),hm⟩ : G)∈L := (tau ⟨e (m : S),hm⟩).property
    have hvalue : e (sigma m)=(l0 : G)*(tau ⟨e (m : S),hm⟩ : G)*(l0 : G)⁻¹ := by
      change e (((l : S)*y)*phi m*((l : S)*y)⁻¹)=_
      rw [map_mul,map_mul,map_inv,map_mul,hphi]
      change ((e lS*e y)*f (e (m : S)))*(e lS*e y)⁻¹=_
      rw [hlS,hsquare]
      change ((l0 : G)*e y*f (e (m : S)))*((l0 : G)*e y)⁻¹=
        (l0 : G)*(e y*f (e (m : S))*(e y)⁻¹)*(l0 : G)⁻¹
      group
    rw [hvalue]
    exact L.mul_mem (L.mul_mem l0.property ht) (L.inv_mem l0.property)
  let restricted : M →* M :=
    { toFun := fun m => ⟨sigma m,hpres m⟩
      map_one' := Subtype.ext (map_one sigma)
      map_mul' := fun m n => Subtype.ext (map_mul sigma (m : S) (n : S)) }
  have hi : Function.Injective restricted := by
    intro m n h
    apply Subtype.ext
    exact sigma.injective (congrArg Subtype.val h)
  let b : MulAut M := MulEquiv.ofBijective restricted
    ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨l,u,?_,?_,?_,huFinite,hc,ho,b,?_⟩
  · simpa only [l,hlS] using hnorm
  · simpa only [l,hlS] using hl0
  · simpa only [l,hlS] using hpower
  · intro m
    rfl

#check exists_original_rational_correction
end Feit.EvenDOriginalRationalRootR49
