import QubitMoments

/-
Move the common point of the two sign classes to the origin. The coefficients q and U are homogeneous. Interpolation gives the three dual functionals, even when a kernel coefficient is zero.
-/

namespace Geometry
open Finset LinearMap
open scoped RealInnerProductSpace
noncomputable section

structure Shift where
  p : V3
  d : ℝ
  hd : 0 < d
  unit : ‖p‖^2+d^2=1

namespace Shift
variable (R : Shift)

def M : V3 →ₗ[ℝ] V3 :=
  R.d • LinearMap.id + (1+R.d)⁻¹ • (innerₗ V3 R.p).smulRight R.p

lemma M_apply (v : V3) : R.M v = R.d • v + (⟪R.p,v⟫/(1+R.d)) • R.p := by
  simp [M,smul_smul,div_eq_mul_inv,mul_comm]

lemma strict : ‖R.p‖ < 1 := by nlinarith [R.unit,R.hd]

lemma fix : R.M R.p = R.p := by
  rw [M_apply,real_inner_self_eq_norm_sq,← add_smul]
  have e : R.d+‖R.p‖^2/(1+R.d)=1 := by
    have hd := R.hd
    field_simp
    nlinarith [R.unit]
  rw [e,one_smul]

lemma symm (x y : V3) : ⟪R.M x,y⟫ = ⟪x,R.M y⟫ := by
  simp only [M_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm R.p x]
  ring

lemma M2 (v : V3) : R.M (R.M v) = R.d^2 • v + ⟪R.p,v⟫ • R.p := by
  rw [R.M_apply v,map_add,map_smul,map_smul,R.fix,R.M_apply,smul_add,smul_smul,smul_smul,
    add_assoc,← add_smul,← sq]
  have e : R.d*(⟪R.p,v⟫/(1+R.d))+⟪R.p,v⟫/(1+R.d) = ⟪R.p,v⟫ := by
    have hd := R.hd
    field_simp
    ring
  rw [e]

lemma normM (v : V3) : ‖R.M v‖^2 = R.d^2*‖v‖^2+⟪R.p,v⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,R.symm,R.M2,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm R.p v]
  ring

lemma inject : Function.Injective R.M := by
  apply (injective_iff_map_eq_zero R.M).mpr
  intro v hv
  have h := R.normM v
  rw [hv,norm_zero] at h
  have hn : ‖v‖^2 = 0 := by
    apply (mul_right_inj' (sq_pos_of_pos R.hd).ne').mp
    nlinarith only [h,sq_nonneg ⟪R.p,v⟫,mul_nonneg (sq_nonneg R.d) (sq_nonneg ‖v‖)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

lemma tr : trace ℝ V3 R.M = 1+2*R.d := by
  have h := R.hd
  unfold M
  rw [map_add,map_smul,map_smul,trace_id,trace_smulRight,innerₗ_apply_apply,
    real_inner_self_eq_norm_sq,show Module.finrank ℝ V3 = 3 by simp [V3]]
  simp only [smul_eq_mul,Nat.cast_ofNat]
  field_simp
  nlinarith [R.unit]

def q (v : V3) := 1-⟪R.p,v⟫
def U (v : V3) := R.M (v-R.p)

lemma q_pos {v : V3} (hv : ‖v‖ ≤ 1) : 0 < R.q v := by
  have h := (real_inner_le_norm R.p v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg R.p))
  unfold q
  linarith [R.strict]

lemma U_ball {v : V3} (hv : ‖v‖ ≤ 1) : ‖R.U v‖ ≤ R.q v := by
  apply (sq_le_sq₀ (norm_nonneg _) (R.q_pos hv).le).mp
  unfold U q
  rw [map_sub,R.fix,norm_sub_sq_real,R.normM,R.symm,R.fix,real_inner_comm R.p v]
  nlinarith only [R.unit,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2)
    (sq_nonneg R.d)]
lemma sum_q (P : Parent) : ∑ i, P.w i * R.q (P.v i) = 1 := by
  have h := congrArg (fun v => ⟪R.p,v⟫) P.center
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at h
  simp only [q,mul_sub,mul_one,sum_sub_distrib,h,P.mass,sub_zero]

lemma sum_U (P : Parent) : ∑ i, P.w i • R.U (P.v i) = -R.p := by
  simp only [U,← map_smul,← map_sum,smul_sub,sum_sub_distrib,← sum_smul,P.center,P.mass,
    one_smul,zero_sub,map_neg,R.fix]

lemma support (P : Parent) (γ : ℝ) (g : V3)
    (h : ∀ i, 0 ≤ γ*R.q (P.v i)+⟪g,R.U (P.v i)⟫) :
    r0*‖R.M g - γ • R.p‖ ≤ γ-⟪R.p,g⟫ := by
  let u := R.M g - γ • R.p
  have h' (i : Five) : 0 ≤ (γ-⟪R.p,g⟫)+⟪u,P.v i⟫ := by
    have e := h i
    unfold U q at e
    rw [map_sub,R.fix,inner_sub_right,← R.symm,real_inner_comm R.p g] at e
    unfold u
    rw [inner_sub_left,real_inner_smul_left]
    linarith
  by_cases hn : u = 0
  · have ht := h' 0
    change r0*‖u‖ ≤ _
    rw [hn,inner_zero_left,add_zero] at ht
    rwa [hn,norm_zero,mul_zero]
  obtain ⟨f,hf,he⟩ := P.ray (-u)
  rw [synth_apply,norm_neg] at he
  have hm : ∑ i, f i = ‖u‖ := congrArg Prod.fst he
  have hv : ∑ i, f i • P.v i = r0 • (-u) := congrArg Prod.snd he
  have hh := congrArg (fun v => ⟪u,v⟫) hv
  simp only [inner_sum,real_inner_smul_right,inner_neg_right,real_inner_self_eq_norm_sq] at hh
  have hv' := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hf i) (h' i))
  simp only [mul_add,sum_add_distrib,← sum_mul,hm,hh] at hv'
  change r0*‖u‖ ≤ _
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn)).mp
  linarith only [hv']

lemma support_square (γ : ℝ) (g : V3) :
    ‖R.M g - γ • R.p‖^2 = (γ-⟪R.p,g⟫)^2+R.d^2*(‖g‖^2-γ^2) := by
  rw [norm_sub_sq_real,R.normM,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    R.symm,R.fix,real_inner_comm R.p g]
  nlinarith only [congrArg (fun z => γ^2*z) R.unit]

lemma support_price (P : Parent) (γ : ℝ) (g : V3) (v : ℝ)
    (hv : ‖g‖^2-γ^2=v^2)
    (h : ∀ i, 0 ≤ γ*R.q (P.v i)+⟪g,R.U (P.v i)⟫) :
    ⟪R.p,g⟫+2/5*R.d*v ≤ γ := by
  have hr : 0 < r0 := by norm_num [r0]
  have hb := R.support P γ g h
  have ha := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) hb 2
  rw [mul_pow,R.support_square,hv] at ha
  have hc : r0^2*R.d^2*v^2 ≤ (1-r0^2)*(γ-⟪R.p,g⟫)^2 := by linarith only [ha]
  have hd : (2/5*R.d*v)^2 ≤ (γ-⟪R.p,g⟫)^2 := by
    have he : 0 < 1-r0^2 := by norm_num [r0]
    apply (mul_le_mul_iff_right₀ he).mp
    nlinarith only [hc,mul_le_mul_of_nonneg_right threshold.2.2.1.le
      (by positivity : 0 ≤ R.d^2*v^2)]
  nlinarith [mul_nonneg hr.le (norm_nonneg (R.M g-γ • R.p))]

end Shift
end
end Geometry

namespace Geometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

structure Pair (P : Parent) where
  K : Kernel P
  R : Shift
  count : K.plus.card = 2
  radial : ∑ i ∈ K.plus, K.c i • (P.v i-R.p) = 0
  e : V3
  unit : ‖e‖=1
  axis : ∀ i ∈ K.plus, ∃ a : ℝ, R.U (P.v i) = a • e
  hit : ∃ i ∈ K.plus, R.U (P.v i) ≠ 0

lemma strict_segment {x y : V3} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hne : x ≠ y)
    {t : ℝ} (ht : 0 < t) (hs : t < 1) : ‖t • x + (1-t) • y‖^2 < 1 := by
  have h : ‖t • x + (1-t) • y‖^2+t*(1-t)*‖x-y‖^2 =
      t*‖x‖^2+(1-t)*‖y‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  nlinarith only [h, mul_pos (mul_pos ht (sub_pos.mpr hs)) hp,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) ht.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2) (sub_nonneg.mpr hs.le)]

lemma Kernel.distinct {P : Parent} (K : Kernel P) {i j : Five}
    (hi : 0 < K.c i) (hj : 0 < K.c j) (hne : i ≠ j) : P.v i ≠ P.v j := by
  intro h
  have h1 (k : Five) : synth P.v (Pi.single k 1) = (1,P.v k) := by
    rw [synth_apply]
    simp [Pi.single_apply,ite_smul]
  obtain ⟨t,ht⟩ := K.spans (Pi.single i 1 - Pi.single j 1)
    (by rw [map_sub,h1,h1,h,sub_self])
  have u := congrFun ht i
  have v := congrFun ht j
  simp [hne,hne.symm] at u v
  rcases le_total t 0 with h | h
  · nlinarith
  · nlinarith

lemma pair_exists (P : Parent) : Nonempty (Pair P) := by
  obtain ⟨K,hK⟩ := Kernel.choose_pair P
  obtain ⟨i,j,hn,he⟩ := card_eq_two.mp hK
  have hi : 0 < K.c i := (mem_filter.mp (show i ∈ K.plus by simp [he])).2
  have hj : 0 < K.c j := (mem_filter.mp (show j ∈ K.plus by simp [he])).2
  have hne := K.distinct hi hj hn
  let t := K.c i/(K.c i+K.c j)
  have ht : 0 < t := by unfold t; positivity
  have hs : t < 1 := by unfold t; rw [div_lt_iff₀ (by positivity)]; linarith
  let p := t • P.v i+(1-t) • P.v j
  have hp : 0 < 1-‖p‖^2 := sub_pos.mpr (strict_segment (P.ball i) (P.ball j) hne ht hs)
  let R : Shift := ⟨p,Real.sqrt (1-‖p‖^2),Real.sqrt_pos.mpr hp,by rw [Real.sq_sqrt hp.le]; ring⟩
  have hu : K.c i • (P.v i-R.p)+K.c j • (P.v j-R.p) = 0 := by
    have ha : (K.c i+K.c j)*t=K.c i := by unfold t; field_simp
    have hq : (K.c i+K.c j) • R.p = K.c i • P.v i + K.c j • P.v j := by
      change (K.c i+K.c j) • p = _
      unfold p
      rw [smul_add,smul_smul,smul_smul,ha,show (K.c i+K.c j)*(1-t) = K.c j by linarith]
    rw [smul_sub,smul_sub,← add_sub_add_comm,← add_smul,hq,sub_self]
  let u := R.U (P.v i)
  have hv : u ≠ 0 := by
    intro hz
    have hv' := R.inject (show R.M (P.v i-R.p)=R.M 0 by rw [map_zero]; exact hz)
    rw [hv',smul_zero,zero_add] at hu
    have h' := (smul_eq_zero.mp hu).resolve_left hj.ne'
    exact hne ((sub_eq_zero.mp hv').trans (sub_eq_zero.mp h').symm)
  let e := ‖u‖⁻¹ • u
  have he' : ‖e‖=1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have h0 : R.U (P.v i) = ‖u‖ • e := by
    unfold e
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  refine ⟨⟨K,R,hK,?_,e,he',?_,⟨i,by simp [he],hv⟩⟩⟩
  · rw [he,sum_pair hn]
    exact hu
  intro k hk
  rw [he,mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨_,h0⟩
  have hab := congrArg R.M hu
  rw [map_add,map_smul,map_smul,map_zero] at hab
  refine ⟨-(K.c i*‖u‖)/(K.c k),?_⟩
  change K.c i • R.U (P.v i)+K.c k • R.U (P.v k)=0 at hab
  apply smul_right_injective V3 hj.ne'
  rw [h0,smul_smul] at hab
  change K.c k • R.U (P.v k) = K.c k • ((-(K.c i * ‖u‖) / K.c k) • e)
  rw [smul_smul (K.c k),mul_div_cancel₀ _ hj.ne',neg_smul]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hab)
end
end Geometry


namespace Geometry
open Finset LinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {P : Parent}

lemma Kernel.interpolate (K : Kernel P) (b : Coeff) (hb : ∑ i, K.c i*b i=0) :
    ∃ s : ℝ, ∃ a : V3, ∀ j, s+⟪a,P.v j⟫=b j := by
  obtain ⟨H,hH⟩ := P.splitting
  let F : V3 →ₗ[ℝ] ℝ := {
    toFun x := ∑ i, H x i*b i
    map_add' x y := by simp [add_mul,sum_add_distrib]
    map_smul' r x := by simp [mul_sum,mul_assoc] }
  let a := (InnerProductSpace.toDual ℝ V3).symm F.toContinuousLinearMap
  refine ⟨∑ i, P.w i*b i,a,?_⟩
  intro j
  have ht : synth P.v (P.w + H (P.v j)) = synth P.v (Pi.single j 1) := by
    rw [map_add,P.total,hH,synth_apply]
    simp [Pi.single_apply,ite_smul]
  obtain ⟨t,h⟩ := K.compare _ _ ht
  have hu : ⟪a,P.v j⟫ = ∑ i, H (P.v j) i * b i :=
    InnerProductSpace.toDual_symm_apply
  rw [hu,← sum_add_distrib]
  have e := congrArg (fun f : Coeff => ∑ i, f i * b i) h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,← mul_sum,hb,
    mul_zero,add_zero] at e
  simp only [sum_add_distrib]
  simpa [Pi.single_apply,ite_mul] using e

lemma Shift.convert_affine (R : Shift) (s : ℝ) (a : V3) :
    ∃ γ : ℝ, ∃ g : V3, ∀ v, γ*R.q v+⟪g,R.U v⟫ = s+⟪a,v⟫ := by
  let γ := (s+⟪a,R.p⟫)/R.d^2
  have hh : γ*R.d^2 = s+⟪a,R.p⟫ := div_mul_cancel₀ _ (sq_pos_of_pos R.hd).ne'
  obtain ⟨g,hg⟩ := (LinearMap.injective_iff_surjective.mp R.inject) (a+γ • R.p)
  refine ⟨γ,g,?_⟩
  intro v
  unfold Shift.q Shift.U
  rw [← R.symm,hg,inner_add_left,inner_sub_right,real_inner_smul_left,inner_sub_right,
    real_inner_self_eq_norm_sq]
  nlinarith only [hh,congrArg (fun x => γ*x) R.unit]

namespace Pair
variable (B : Pair P)
def base : Finset Five := B.K.plusᶜ
def q (i : Five) := B.R.q (P.v i)
def U (i : Five) := B.R.U (P.v i)

lemma base_card : B.base.card = 3 := by
  simp [base,card_compl,B.count,Five]

lemma balanced : ∑ i ∈ B.K.plus, B.K.c i • B.U i = 0 := by
  simp only [U,Shift.U,← map_smul,← map_sum,B.radial,map_zero]

lemma coeff_pos : 0 < ∑ i ∈ B.K.plus, B.K.c i * B.q i := by
  apply sum_pos
  · intro i hi
    exact mul_pos (mem_filter.mp hi).2 (B.R.q_pos (P.ball i))
  · exact card_pos.mp (by rw [B.count]; decide)

lemma interpolation (b : Coeff) (hb : ∑ i, B.K.c i*b i=0) :
    ∃ γ : ℝ, ∃ g : V3, ∀ j, γ*B.q j+⟪g,B.U j⟫ = b j := by
  obtain ⟨s,a,h⟩ := B.K.interpolate b hb
  obtain ⟨γ,g,hg⟩ := B.R.convert_affine s a
  exact ⟨γ,g,fun j => (hg _).trans (h j)⟩

lemma value_at_center {b : Coeff} {γ : ℝ} {g : V3}
    (h : ∀ j, γ*B.q j+⟪g,B.U j⟫ = b j) :
    γ*(∑ i ∈ B.K.plus,B.K.c i*B.q i) = ∑ i ∈ B.K.plus, B.K.c i*b i := by
  have e := congrArg (fun x => ⟪g,x⟫) B.balanced
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at e
  simp_rw [← h,mul_add,sum_add_distrib,e,add_zero]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma pole_normal : ∃ f : V3, ⟪f,B.e⟫=1 ∧ ∀ i ∈ B.base, ⟪f,B.U i⟫=0 := by
  let b : Coeff := fun i => if i ∈ B.K.plus then ⟪B.e,B.U i⟫ else 0
  have he : ∑ i ∈ B.K.plus, B.K.c i*b i=0 := by
    have h := congrArg (fun x => ⟪B.e,x⟫) B.balanced
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at h
    rw [← h]
    exact sum_congr rfl fun i hi => by simp [b,hi]
  have h0 : ∑ i, B.K.c i*b i=0 := by
    rw [← he]
    exact (sum_subset (subset_univ _) fun i _ hi => by simp [b,hi]).symm
  obtain ⟨γ,g,hg⟩ := B.interpolation b h0
  have hc := B.value_at_center hg
  rw [he] at hc
  have hγ := (mul_eq_zero.mp hc).resolve_right B.coeff_pos.ne'
  simp only [hγ,zero_mul,zero_add] at hg
  refine ⟨g,?_,?_⟩
  · obtain ⟨i,hi,hne⟩ := B.hit
    obtain ⟨a,ha⟩ := B.axis i hi
    have hu : B.U i = a • B.e := ha
    have hn := (smul_ne_zero_iff.mp (ha ▸ hne : a • B.e ≠ 0)).1
    have hh := hg i
    simp only [b,hi,ite_true,hu,real_inner_smul_right,real_inner_self_eq_norm_sq,
      B.unit,one_pow] at hh
    exact (mul_right_inj' hn).mp hh
  intro i hi
  simpa [b,show i ∉ B.K.plus from mem_compl.mp hi] using hg i

end Pair
end
end Geometry


namespace Geometry.Pair
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {P : Parent} (B : Pair P)

def a (i : Five) := B.q i + ⟪B.e,B.U i⟫

lemma radius (i : Five) : ‖B.U i‖ ≤ B.q i := B.R.U_ball (P.ball i)

lemma a_nonneg (i : Five) : 0 ≤ B.a i := by
  have h := abs_real_inner_le_norm B.e (B.U i)
  rw [B.unit,one_mul] at h
  unfold a
  linarith [(abs_le.mp h).1,B.radius i]

lemma plus_size : ∑ i ∈ B.K.plus, B.K.c i*B.a i = ∑ i ∈ B.K.plus, B.K.c i*B.q i := by
  have h := congrArg (fun x => ⟪B.e,x⟫) B.balanced
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at h
  simp only [a,mul_add,sum_add_distrib,h,add_zero]

lemma annihilate_axis (g : V3) (hg : ∀ i ∈ B.K.plus, ⟪g,B.U i⟫ = 0) :
    ⟪g,B.e⟫=0 := by
  obtain ⟨i,hi,hne⟩ := B.hit
  obtain ⟨t,ht⟩ := B.axis i hi
  have hn := (smul_ne_zero_iff.mp (ht ▸ hne : t • B.e ≠ 0)).1
  have h := hg i hi
  rw [show B.U i=t • B.e from ht,real_inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left hn

lemma facet (i : Five) (hi : i ∈ B.base) :
    ∃ γ : ℝ, ∃ k : V3, ⟪B.e,k⟫ = 0 ∧
    (∀ j ∈ B.base, γ*B.a j+⟪k,B.U j⟫ = if i=j then 1 else 0) ∧
    2/5*B.R.d*‖k‖ ≤ (1-⟪B.R.p,B.e⟫)*γ-⟪B.R.p,k⟫ := by
  let D := ∑ j ∈ B.K.plus, B.K.c j*B.q j
  have hD : 0 < D := B.coeff_pos
  let γ := -B.K.c i / D
  have hg : γ*D = -B.K.c i := div_mul_cancel₀ _ hD.ne'
  have hγ : 0 ≤ γ := by
    have h : i ∉ B.K.plus := mem_compl.mp hi
    simp [Kernel.plus] at h
    exact div_nonneg (neg_nonneg.mpr h) hD.le
  let b : Coeff := fun j => if j ∈ B.K.plus then γ*B.a j else if i=j then 1 else 0
  have h1 : ∑ j ∈ B.K.plus, B.K.c j*b j = γ*D := by
    unfold D
    rw [← B.plus_size,mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [b,hj,ite_true]
    ring
  have h2 : ∑ j ∈ B.base, B.K.c j*b j = B.K.c i := by
    rw [sum_eq_single i]
    · simp [b,show i ∉ B.K.plus from mem_compl.mp hi]
    · intro j hj hne
      simp [b,show j ∉ B.K.plus from mem_compl.mp hj,hne.symm]
    · exact fun h => (h hi).elim
  have h0 : ∑ j, B.K.c j*b j=0 := by
    rw [← sum_add_sum_compl B.K.plus]
    exact (congrArg₂ (·+·) h1 h2).trans (by rw [hg,neg_add_cancel])
  obtain ⟨δ,g,he⟩ := B.interpolation b h0
  have he' := B.value_at_center he
  rw [h1] at he'
  have hδ : δ = γ := (mul_left_inj' hD.ne').mp he'
  subst δ
  let k := g-γ • B.e
  have hk : ⟪k,B.e⟫=0 := by
    apply B.annihilate_axis
    intro j hj
    have hh := he j
    simp only [b,hj,ite_true,a] at hh
    unfold k
    rw [inner_sub_left,real_inner_smul_left]
    linarith
  have hgk : g=k+γ • B.e := by unfold k; abel
  refine ⟨γ,k,by rw [real_inner_comm,hk],?_,?_⟩
  · intro j hj
    have hh := he j
    rw [hgk,inner_add_left,real_inner_smul_left] at hh
    simp only [b,show j ∉ B.K.plus from mem_compl.mp hj,ite_false] at hh
    unfold a
    linarith
  have hv : ‖g‖^2-γ^2=‖k‖^2 := by
    rw [hgk,norm_add_sq_real,real_inner_smul_right,hk,norm_smul,B.unit,
      Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have hp := B.R.support_price P γ g ‖k‖ hv (by
    intro j
    change 0 ≤ γ*B.q j+⟪g,B.U j⟫
    rw [he]
    unfold b
    split
    · exact mul_nonneg hγ (B.a_nonneg j)
    split <;> norm_num)
  rw [hgk,inner_add_right,real_inner_smul_right] at hp
  linarith
end
end Geometry.Pair
