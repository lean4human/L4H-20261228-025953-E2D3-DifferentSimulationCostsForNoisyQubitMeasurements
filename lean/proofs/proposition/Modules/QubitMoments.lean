import QubitBasis

/-
Use the affine kernel and its two sign classes, following the geometric reduction suggested on the topic discussion in issue 2. Here a separate finite measurement on each sign class gives a trace bound directly by summing diagonal coefficients.
-/

namespace Geometry
open Finset Matrix
open scoped ComplexOrder
noncomputable section

def synth (v : Five → V3) : Coeff →ₗ[ℝ] Space where
  toFun d := ∑ i, d i • ((1:ℝ),v i)
  map_add' d e := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' t d := by simp [smul_sum,smul_smul]

lemma synth_apply (v : Five → V3) (d : Coeff) :
    synth v d = (∑ i, d i, ∑ i, d i • v i) := by
  apply Prod.ext <;> simp [synth,Prod.fst_sum,Prod.snd_sum]

structure Parent where
  w : Coeff
  v : Five → V3
  pos : ∀ i, 0 ≤ w i
  ball : ∀ i, ‖v i‖ ≤ 1
  total : synth v w = (1,0)
  rep : ∀ {m : ℕ}, 0 < m → ∀ z : Fin m → V3, ∑ i, z i = 0 →
    ∃ f : Fin m → Coeff, (∀ i j, 0 ≤ f i j) ∧
      (∑ i, f i) = (∑ i, ‖z i‖) • w ∧
      ∀ i, synth v (f i) = (‖z i‖, r0 • z i)

lemma make_parent (h : measurementBudget r0 5) : Nonempty Parent := by
  obtain ⟨M,hM,sim⟩ := h
  choose w v hw hv he using fun j => exists_encoding (hM.1 j)
  refine ⟨⟨w,v,hw,hv,?_,?_⟩⟩
  · apply encode_inj
    rw [encode_one]
    change encode (∑ i, w i • ((1:ℝ),v i)) = _
    rw [map_sum]
    simpa only [he] using hM.2
  intro m hm z hz
  let a := ∑ i, ‖z i‖
  have ha : 0 ≤ a := sum_nonneg fun i _ => norm_nonneg _
  by_cases h0 : a = 0
  · have hv0 : ∀ i, z i = 0 := by
      intro i
      have hle : ‖z i‖ ≤ a := single_le_sum (f := fun i => ‖z i‖)
        (fun j _ => norm_nonneg _) (mem_univ i)
      exact norm_le_zero_iff.mp (by linarith)
    refine ⟨fun _ => 0,fun i j => le_rfl,?_,?_⟩
    · change _ = a • w
      simp [h0]
    · intro i
      rw [hv0]
      simp
      rfl
  let E : Fin m → QubitEffect := fun i => a⁻¹ • encode (‖z i‖,z i)
  have hmE : qubitMeasurement E := by
    refine ⟨fun i => (encode_ray (z i)).smul (inv_nonneg.mpr ha),?_⟩
    unfold E
    rw [← smul_sum,← map_sum,← map_smul,← encode_one]
    congr 1
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.fst_sum,smul_eq_mul]
      exact inv_mul_cancel₀ h0
    simp [Prod.snd_sum,hz]
  obtain ⟨p,hpos,hs,hr⟩ := sim m hm E hmE
  refine ⟨fun i j => a*(p j i*w j),fun i j => mul_nonneg ha (mul_nonneg (hpos j i) (hw j)),?_,?_⟩
  · funext j
    rw [Finset.sum_apply, ← mul_sum, ← sum_mul, hs, one_mul]
    rfl
  intro i
  have hE : a • noisyQubitEffect r0 (E i) = encode (‖z i‖,r0 • z i) := by
    unfold E
    rw [← map_smul,encode_noise,← map_smul]
    congr 1
    apply Prod.ext
    · simp [smul_smul,h0]
    simp only [Prod.smul_snd,smul_smul]
    rw [show a*(r0*a⁻¹)=r0 by field_simp]
  apply encode_inj
  rw [← hE,hr,smul_sum]
  change encode (∑ j, (a*(p j i*w j)) • ((1:ℝ),v j)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [he,map_smul,map_smul,smul_smul,smul_smul,mul_assoc]

end
end Geometry

namespace Geometry
open Finset Module LinearMap
noncomputable section

namespace Parent
variable (P : Parent)

lemma mass : ∑ i, P.w i = 1 := by
  have h := P.total
  rw [synth_apply] at h
  exact congrArg Prod.fst h

lemma center : ∑ i, P.w i • P.v i = 0 := by
  have h := P.total
  rw [synth_apply] at h
  exact congrArg Prod.snd h

lemma ray (z : V3) : ∃ f : Coeff, (∀ i, 0 ≤ f i) ∧ synth P.v f = (‖z‖,r0 • z) := by
  obtain ⟨f,hf,_,he⟩ := P.rep (m:=2) (by decide) ![z,-z] (by simp [Fin.sum_univ_two])
  exact ⟨f 0,hf 0,he 0⟩

lemma full : LinearMap.range (synth P.v) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  rintro ⟨t,v⟩
  obtain ⟨f,_,hf⟩ := P.ray (r0⁻¹ • v)
  refine ⟨f+(t-‖r0⁻¹ • v‖) • P.w,?_⟩
  rw [map_add,map_smul,hf,P.total]
  have hr : r0 ≠ 0 := by norm_num [r0]
  apply Prod.ext <;> simp [smul_smul,hr]

lemma kernel_one : finrank ℝ (LinearMap.ker (synth P.v)) = 1 := by
  have h := (synth P.v).finrank_range_add_finrank_ker
  rw [P.full,finrank_top] at h
  have hd : finrank ℝ Space = 4 := by simp [Space,V3,Module.finrank_prod]
  have hc : finrank ℝ Coeff = 5 := by simp [Coeff,Five]
  omega

lemma splitting : ∃ H : V3 →ₗ[ℝ] Coeff, ∀ z : V3, synth P.v (H z) = (0,z) := by
  obtain ⟨L,hL⟩ := (synth P.v).exists_rightInverse_of_surjective P.full
  refine ⟨L.comp (LinearMap.inr ℝ ℝ V3),?_⟩
  intro z
  exact DFunLike.congr_fun hL (0,z)

end Parent

structure Kernel (P : Parent) where
  c : Coeff
  nz : c ≠ 0
  hc : synth P.v c = 0
  spans : ∀ f : Coeff, synth P.v f = 0 → ∃ t : ℝ, f = t • c

theorem Parent.has_kernel (P : Parent) : Nonempty (Kernel P) := by
  obtain ⟨c,hn,hc⟩ := finrank_eq_one_iff'.mp P.kernel_one
  refine ⟨⟨c.val,?_,c.property,?_⟩⟩
  · intro h
    exact hn (Subtype.ext h)
  intro f hf
  obtain ⟨t,ht⟩ := hc ⟨f,hf⟩
  exact ⟨t, congrArg Subtype.val ht.symm⟩

namespace Kernel
variable {P : Parent} (K : Kernel P)

lemma sums : (∑ i, K.c i) = 0 ∧ (∑ i, K.c i • P.v i) = 0 := by
  have h := K.hc
  rw [synth_apply] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

lemma compare (f g : Coeff) (he : synth P.v f = synth P.v g) :
    ∃ t : ℝ, f = g + t • K.c := by
  obtain ⟨t,h⟩ := K.spans (f-g) (by rw [map_sub, he, sub_self])
  exact ⟨t,by rw [← h]; abel⟩

lemma mass_zero {f : Coeff} (hf : ∀ i, 0 ≤ f i) (h : synth P.v f = 0) : f = 0 := by
  rw [synth_apply] at h
  have he : ∑ i, f i = 0 := congrArg Prod.fst h
  funext i
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp he i (mem_univ _)

lemma scalar_zero {t : ℝ} (h : t • K.c = 0) : t = 0 :=
  (smul_eq_zero.mp h).resolve_right K.nz

end Kernel
end
end Geometry


namespace Geometry
open Finset
noncomputable section

structure SectionMap (P : Parent) where
  H : V3 →ₗ[ℝ] Coeff
  right : ∀ z, synth P.v (H z) = (0,z)

namespace Kernel
variable {P : Parent} (K : Kernel P) (S : SectionMap P)

def flip : Kernel P where
  c := -K.c
  nz := neg_ne_zero.mpr K.nz
  hc := by rw [map_neg,K.hc,neg_zero]
  spans f hf := by
    obtain ⟨t,rfl⟩ := K.spans f hf
    exact ⟨-t,by simp⟩

lemma decompose (f : Coeff) (z : V3) (hf : synth P.v f = (‖z‖,r0 • z)) :
    ∃ t : ℝ, f = ‖z‖ • P.w + r0 • S.H z + t • K.c := by
  apply K.compare
  rw [hf,map_add,map_smul,map_smul,P.total,S.right]
  apply Prod.ext <;> simp

lemma lift_data (z : Five → V3) (hz : ∑ i, z i = 0) :
    ∃ t : Coeff, (∑ i, t i = 0) ∧
      (∀ i, z i = 0 → t i = 0) ∧
      ∀ i j, 0 ≤ ‖z i‖ * P.w j + r0 * S.H (z i) j + t i * K.c j := by
  obtain ⟨f,hpos,hs,he⟩ := P.rep (by decide : 0 < 5) z hz
  choose t ht using fun i => K.decompose S (f i) (z i) (he i)
  refine ⟨t,?_,?_,?_⟩
  · apply K.scalar_zero
    simp_rw [ht] at hs
    rw [sum_add_distrib,sum_add_distrib,← sum_smul,← smul_sum,← map_sum,hz,map_zero,
      smul_zero,add_zero,← sum_smul] at hs
    exact add_left_cancel (hs.trans (add_zero _).symm)
  · intro i hi
    have hn : f i = 0 := mass_zero (P:=P) (hpos i) (by rw [he,hi]; simp)
    apply K.scalar_zero
    have e := ht i
    simpa [hi,hn] using e.symm
  intro i j
  have e := hpos i j
  rw [ht] at e
  exact e

def plus : Finset Five := univ.filter fun i => 0 < K.c i
def minus : Finset Five := univ.filter fun i => K.c i < 0
def nulls : Finset Five := univ.filter fun i => K.c i = 0

lemma pos_test (b : Five → V3) (hb : ∑ i ∈ K.plus, K.c i • b i = 0) :
    r0 * (∑ i ∈ K.plus, S.H (b i) i) ≤ ∑ i ∈ K.plus, P.w i*‖b i‖ := by
  classical
  let z : Five → V3 := fun i => if i ∈ K.plus then -(K.c i • b i) else 0
  have hz : ∑ i, z i = 0 := by
    unfold z
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_neg_distrib,hb,neg_zero]
  obtain ⟨t,ht,he,hpos⟩ := K.lift_data S z hz
  have ht' : ∑ i ∈ K.plus, t i = 0 := by
    rw [← ht]
    exact sum_subset (subset_univ _) (fun i _ hi => he i (by simp [z,hi]))
  rw [mul_sum, ← sub_nonneg, ← sum_sub_distrib]
  have hadd := congrArg (fun a => (∑ i ∈ K.plus, (P.w i*‖b i‖-r0*S.H (b i) i))+a) ht'
  simp only [add_zero,← sum_add_distrib] at hadd
  rw [← hadd]
  apply sum_nonneg
  intro i hi
  have hc := (mem_filter.mp hi).2
  have h := hpos i i
  rw [show z i = -(K.c i • b i) by simp [z,hi],norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos hc,map_neg,map_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at h
  apply nonneg_of_mul_nonneg_right _ hc
  linarith only [h]

lemma zero_test (b : Five → V3) :
    r0 * (∑ i ∈ K.nulls, S.H (b i) i) ≤ ∑ i ∈ K.nulls, P.w i*‖b i‖ := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨f,hf,he⟩ := P.ray (-(b i))
  obtain ⟨t,ht⟩ := K.decompose S f (-(b i)) he
  have h := hf i
  rw [ht,norm_neg,map_neg,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      Pi.smul_apply,Pi.neg_apply,(mem_filter.mp hi).2] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

end Kernel
end
end Geometry


namespace Geometry
open Finset LinearMap
noncomputable section
variable {P : Parent}
namespace SectionMap

lemma moment (S : SectionMap P) (p x : V3) : ∑ i, S.H x i • (P.v i-p) = x := by
  have h := S.right x
  rw [synth_apply] at h
  have h1 : ∑ i, S.H x i = 0 := congrArg Prod.fst h
  have h2 : ∑ i, S.H x i • P.v i = x := congrArg Prod.snd h
  simp_rw [smul_sub]
  rw [sum_sub_distrib,h2,← sum_smul,h1,zero_smul,sub_zero]

lemma moment_trace (S : SectionMap P) (p : V3) (T : V3 →ₗ[ℝ] V3) :
    ∑ i, S.H (T (P.v i-p)) i = trace ℝ V3 T := by
  let F : Five → V3 →ₗ[ℝ] ℝ := fun i => (LinearMap.proj i).comp S.H
  have e : (∑ i, (F i).smulRight (T (P.v i-p))) = T := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change ∑ i, S.H x i • T (P.v i-p) = T x
    simp_rw [← map_smul]
    rw [← map_sum,S.moment]
  have ht := congrArg (trace ℝ V3) e
  rw [map_sum] at ht
  simp only [trace_smulRight] at ht
  exact ht
end SectionMap

namespace Kernel
variable (K : Kernel P)

lemma split_sum {E : Type} [AddCommMonoid E] (f : Five → E) :
    (∑ i ∈ K.plus, f i) + (∑ i ∈ K.minus, f i) + (∑ i ∈ K.nulls, f i) = ∑ i, f i := by
  unfold plus minus nulls
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (K.c i) 0 with h|h|h
  · simp [h,h.not_gt,h.ne]
  · simp [h]
  · simp [h,h.not_gt,h.ne']

lemma flip_plus : K.flip.plus = K.minus := by
  ext i
  simp [plus,minus,flip]

lemma negative_test (S : SectionMap P) (b : Five → V3)
    (hb : ∑ i ∈ K.minus, K.c i • b i = 0) :
    r0 * (∑ i ∈ K.minus, S.H (b i) i) ≤ ∑ i ∈ K.minus, P.w i*‖b i‖ := by
  rw [← K.flip_plus]
  apply K.flip.pos_test
  rw [K.flip_plus]
  simpa [flip,neg_smul,sum_neg_distrib] using hb

lemma diagonal_test (S : SectionMap P) (b : Five → V3)
    (hp : ∑ i ∈ K.plus, K.c i • b i = 0)
    (hn : ∑ i ∈ K.minus, K.c i • b i = 0) :
    r0 * (∑ i, S.H (b i) i) ≤ ∑ i, P.w i*‖b i‖ := by
  rw [← K.split_sum (fun i => S.H (b i) i),← K.split_sum (fun i => P.w i*‖b i‖),
    mul_add,mul_add]
  exact add_le_add (add_le_add (K.pos_test S b hp) (K.negative_test S b hn)) (K.zero_test S b)

lemma norm_test (p : V3) (hp : ∑ i ∈ K.plus, K.c i • (P.v i-p) = 0)
    (T : V3 →ₗ[ℝ] V3) : r0 * trace ℝ V3 T ≤ ∑ i, P.w i*‖T (P.v i-p)‖ := by
  obtain ⟨H,hH⟩ := P.splitting
  let S : SectionMap P := ⟨H,hH⟩
  have hn : ∑ i ∈ K.minus, K.c i • (P.v i-p) = 0 := by
    have e := K.split_sum (fun i => K.c i • (P.v i-p))
    have he : ∑ i ∈ K.nulls, K.c i • (P.v i-p) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [(mem_filter.mp hi).2,zero_smul]
    rw [hp,he,add_zero,zero_add] at e
    rw [e]
    simp_rw [smul_sub]
    rw [sum_sub_distrib,← sum_smul,K.sums.1,K.sums.2,zero_smul,sub_zero]
  rw [← S.moment_trace p T]
  apply K.diagonal_test S (fun i => T (P.v i-p))
  · simp_rw [← map_smul]
    rw [← map_sum,hp,map_zero]
  · simp_rw [← map_smul]
    rw [← map_sum,hn,map_zero]

end Kernel
end
end Geometry


namespace Geometry
open Finset LinearMap
noncomputable section
namespace Kernel
variable {P : Parent} (K : Kernel P)

def dropCoord (i : Five) : Coeff →ₗ[ℝ] Coeff where
  toFun f := f - (f i / K.c i) • K.c
  map_add' f g := by simp only [Pi.add_apply, add_div, add_smul]; abel
  map_smul' t f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,
      smul_smul,mul_div_assoc]

lemma drop_apply (i : Five) (f : Coeff) :
    K.dropCoord i f = f - (f i / K.c i) • K.c := rfl

lemma drop_preserves (i : Five) (f : Coeff) :
    synth P.v (K.dropCoord i f) = synth P.v f := by
  rw [drop_apply,map_sub,map_smul,K.hc,smul_zero,sub_zero]

lemma drop_pos {i : Five} (hi : 0 < K.c i) (hn : ∀ j, i ≠ j → K.c j ≤ 0)
    {f : Coeff} (hf : ∀ j, 0 ≤ f j) (j : Five) : 0 ≤ K.dropCoord i f j := by
  rw [drop_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [div_mul_cancel₀ _ hi.ne',sub_self]
  exact sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hf i) hi.le) (hn j h)) (hf j))

lemma no_singleton {i : Five} (hi : 0 < K.c i) (hn : ∀ j, i ≠ j → K.c j ≤ 0) : False := by
  obtain ⟨H,hH⟩ := P.splitting
  let S : SectionMap P := ⟨H,hH⟩
  let S' : SectionMap P := ⟨(K.dropCoord i).comp H,
    fun z => (K.drop_preserves i _).trans (hH z)⟩
  let w := K.dropCoord i P.w
  have hw : ∑ j, w j = 1 := by
    have he := (K.drop_preserves i P.w).trans P.total
    rw [synth_apply] at he
    exact congrArg Prod.fst he
  have hd : K.dropCoord i K.c = 0 := by
    rw [drop_apply,div_self hi.ne',one_smul,sub_self]
  have he : ∀ j, r0 * S'.H (P.v j) j ≤ w j := by
    intro j
    obtain ⟨f,hf,hv⟩ := P.ray (-P.v j)
    obtain ⟨t,ht⟩ := K.decompose S f (-P.v j) hv
    have hp := K.drop_pos hi hn hf j
    rw [ht,map_add,map_smul,hd,smul_zero,add_zero,map_add,map_smul,map_smul,norm_neg,
      map_neg,map_neg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.neg_apply,
      smul_eq_mul,smul_eq_mul] at hp
    change r0*(K.dropCoord i (S.H (P.v j))) j ≤ K.dropCoord i P.w j
    nlinarith only [hp,mul_le_mul_of_nonneg_right (P.ball j) (K.drop_pos hi hn P.pos j)]
  have h := sum_le_sum (s:=univ) (fun j _ => he j)
  rw [← mul_sum,hw] at h
  have ht := S'.moment_trace 0 LinearMap.id
  simp only [sub_zero,id_apply,trace_id] at ht
  rw [ht,show Module.finrank ℝ V3 = 3 by simp [V3]] at h
  norm_num [r0] at h

lemma plus_two : 2 ≤ K.plus.card := by
  have h : ∃ i, 0 < K.c i := by
    by_contra! hn
    apply K.nz
    funext i
    have he := (sum_eq_zero_iff_of_nonpos (s:=univ) (fun j _ => hn j)).mp K.sums.1 i (mem_univ _)
    exact he
  obtain ⟨i,hi⟩ := h
  have h' : ∃ j, i ≠ j ∧ 0 < K.c j := by
    by_contra! hn
    exact K.no_singleton hi hn
  obtain ⟨j,hij,hj⟩ := h'
  have hs : {i,j} ⊆ K.plus := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [plus] <;> assumption
  simpa [hij] using card_le_card hs

lemma choose_pair (P : Parent) : ∃ K : Kernel P, K.plus.card = 2 := by
  obtain ⟨K⟩ := P.has_kernel
  have h1 := K.plus_two
  have h2 := K.flip.plus_two
  rw [K.flip_plus] at h2
  have hs := K.split_sum (fun _ => (1:ℕ))
  simp [Five] at hs
  by_cases he : K.plus.card = 2
  · exact ⟨K,he⟩
  refine ⟨K.flip,?_⟩
  rw [K.flip_plus]
  omega
end Kernel
end
end Geometry
