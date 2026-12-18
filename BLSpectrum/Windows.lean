module
public import BLSpectrum.Tests
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
@[expose] public section
open Filter Set Topology MeasureTheory
open scoped ENNReal
namespace BLSpectrum

/-- Rational centers are automatically in reduced form. -/
theorem late_center {x : ℝ} (hx : Irrational x) (hb : |x| ≤ 1) (N : ℕ) :
    ∃ z : ℚ, N ≤ z.den ∧ |x - z| < 1 / (z.den : ℝ)^2 := by
  by_contra! h
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  have hf := ((Set.finite_Icc (-(2*N : ℤ)) (2*N : ℤ)).prod
    (Set.finite_Icc 0 N)).image (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)
  refine hf.subset ?_
  intro z hz
  change |x - z| < 1 / (z.den : ℝ)^2 at hz
  have hd : z.den < N := lt_of_not_ge (fun h' => hz.not_ge (h z h'))
  have hd' : (z.den : ℝ) < N := by exact_mod_cast hd
  have hp : (1 : ℝ) ≤ z.den := by exact_mod_cast z.pos
  have he := hz.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ hp (n := 2)))
  have hq : |(z : ℝ)| ≤ 2 := by
    rw [abs_lt] at he
    rw [abs_le] at hb ⊢
    norm_num at he
    constructor <;> linarith
  have hn : |(z.num : ℝ)| ≤ 2 * N := by
    rw [Rat.cast_def,abs_div,abs_of_pos (by linarith : (0:ℝ)<z.den)] at hq
    linarith [(div_le_iff₀ (by linarith : (0:ℝ)<z.den)).mp hq]
  have hn' : |z.num| ≤ 2 * N := by exact_mod_cast hn
  exact ⟨(z.num,z.den),⟨abs_le.mp hn',Nat.zero_le _,hd.le⟩,Rat.num_div_den z⟩

def window (s : ℝ) (z : ℚ) : Set ℝ :=
  Ioo ((z : ℝ) - (z.den : ℝ)^(-s)) ((z : ℝ) + (z.den : ℝ)^(-s))

theorem window_mem_iff {s y : ℝ} {z : ℚ} :
    y ∈ window s z ↔ |y - (z : ℝ)| < (z.den : ℝ)^(-s) := by
  rw [window, mem_Ioo,abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith


theorem late_window {x s : ℝ} (hx : Irrational x) (hb : |x| ≤ 1) (hs : 0 < s)
    {U : Set ℝ} (hU : U ∈ 𝓝 x) (N : ℕ) :
    ∃ z : ℚ, N ≤ z.den ∧ |x - z| < 1 / (z.den : ℝ)^2 ∧
      (z : ℝ) ∈ U ∧ window s z ⊆ U := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)^2 + (n : ℝ)^(-s)) atTop (𝓝 0) := by
    have ht₁ := (tendsto_pow_atTop (α := ℝ) (show (2 : ℕ) ≠ 0 by decide)).comp
      tendsto_natCast_atTop_atTop
    simpa only [one_div, zero_add, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp ht₁).add
        ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  obtain ⟨z,hz,he⟩ := late_center hx hb (max N K)
  have hm : 1 / (z.den : ℝ)^2 + (z.den : ℝ)^(-s) < δ :=
    hK _ (le_trans (le_max_right ..) hz)
  have hi : window s z ⊆ U := by
    intro y hy
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq]
    apply (abs_sub_le y (z : ℝ) x).trans_lt
    rw [abs_sub_comm (z : ℝ) x]
    linarith [window_mem_iff.mp hy]
  have hp : (0 : ℝ) < z.den := by exact_mod_cast z.pos
  exact ⟨z, le_trans (le_max_left ..) hz, he, hi (by rw [window_mem_iff,sub_self,abs_zero]; positivity),hi⟩

def LocalTail (d : ℕ) (w x : ℝ) : Prop :=
  ∀ i : ℕ, ∃ (f : ℕ → ℝ≥0∞) (N Q : ℕ), (∑' t, f t) ≠ ∞ ∧
    ∀ z : ℚ, Q ≤ z.den → (z : ℝ) ∈ Ioo (0:ℝ) 1 → |x-z| < 1 / (z.den : ℝ)^2 →
    ∀ t ≥ N, volume (window (w+1) z ∩ bad d w i t) ≤ f t * volume (window (w+1) z)

theorem survives_tail {I G : Set ℝ} {B : ℕ → Set ℝ} {f : ℕ → ℝ≥0∞}
    (hpos : volume I ≠ 0) (hfin : volume I ≠ ∞) (hG : volume (I ∩ G) = volume I)
    (hf : (∑' t, f t) < 1) (hB : ∀ t, volume (I ∩ B t) ≤ f t * volume I) :
    ∃ y ∈ I, y ∈ G ∧ ∀ t, y ∉ B t := by
  by_contra! h
  have hsub : I ∩ G ⊆ ⋃ t, I ∩ B t := by
    rintro y ⟨hy,hg⟩
    obtain ⟨t,ht⟩ := h y hy hg
    exact mem_iUnion.mpr ⟨t,hy,ht⟩
  have hv := (measure_mono (μ := volume) hsub).trans (measure_iUnion_le _)
  rw [hG] at hv
  have hl := hv.trans (ENNReal.tsum_le_tsum hB)
  rw [ENNReal.tsum_mul_right] at hl
  exact (show (∑' t, f t) * volume I < volume I by
    simpa using ENNReal.mul_lt_mul_left hpos hfin hf).not_ge hl

theorem bad_mono {d : ℕ} {w : ℝ} {i j t : ℕ} (hij : i ≤ j) :
    bad d w i t ⊆ bad d w j t := by
  rintro x ⟨a,ha,hH,hv⟩
  refine ⟨a,ha,hH,hv.trans (Real.exp_le_exp.mpr ?_)⟩
  have he : slack j ≤ slack i := by
    unfold slack
    gcongr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add_right he w)) (by positivity)

def Typical (d : ℕ) (w : ℝ) (x : ℝ) : Prop :=
  Transcendental ℚ x ∧ x ∈ Ioo (0 : ℝ) 1 ∧ PolyAvoid d x w ∧ LocalTail d w x

theorem extend_stage {d : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hg : ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → Typical d w x) :
    ExtendTests {x | Typical d w x} (bad d w) (w+1) := by
  intro x hx T hT n ε hε
  obtain ⟨ht,hx',_,htail⟩ := hx
  obtain ⟨f,N,Q,hf,hb⟩ := htail n
  obtain ⟨M,hM,hsum⟩ := ((eventually_ge_atTop N).and
    ((ENNReal.tendsto_sum_nat_add f hf).eventually (gt_mem_nhds zero_lt_one))).exists
  have hu : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0 : ℝ) 1 ∧ |y-x| < ε ∧
      ∀ i ∈ Iic n, ∀ t ∈ Iio M, T i ≤ t → y ∉ bad d w i t := by
    have ha : ∀ᶠ y in 𝓝 x, |y-x| < ε := by
      simpa only [Metric.mem_ball, Real.dist_eq] using
        (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x ε from Metric.ball_mem_nhds _ hε)
    refine (show ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hx').and
      (ha.and ((eventually_all_finite (finite_Iic n)).mpr ?_))
    intro i _
    apply (eventually_all_finite (finite_Iio M)).mpr
    intro t _
    by_cases h : T i ≤ t
    · have ev : ∀ᶠ y in 𝓝 x, y ∉ bad d w i t :=
        (bad_closed d w i t).isOpen_compl.mem_nhds (hT i t h)
      exact ev.mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ e => (h e).elim
  have ha : |x| ≤ 1 := by rw [abs_of_pos hx'.1]; exact hx'.2.le
  obtain ⟨z,hz,he,hz',hi⟩ := late_window ht.irrational ha
    (show 0 < w+1 by linarith) hu (max Q n)
  let I := window (w+1) z
  have hp : volume I ≠ 0 := by
    have hzden : (0 : ℝ) < z.den := by exact_mod_cast z.pos
    unfold I window
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.rpow_pos_of_pos hzden (-(w+1))])).ne'
  have hG : volume (I ∩ {y | Typical d w y}) = volume I := by
    apply measure_congr
    filter_upwards [hg] with y hy
    exact propext ⟨fun h => h.1,fun h => ⟨h,hy (hi h).1⟩⟩
  obtain ⟨y,hy,hyg,hyb⟩ := survives_tail (I := I) (B := fun k => bad d w n (k+M))
    (f := fun k => f (k+M)) hp measure_Ioo_lt_top.ne hG hsum
    (fun k => hb z ((le_max_left ..).trans hz) hz'.1 he (k+M) (by omega))
  refine ⟨y,hyg,(hi hy).2.1,?_,z.den,(le_max_right ..).trans hz,z.num,?_⟩
  · intro i hi' t ht'
    by_cases hlt : t < M
    · exact (hi hy).2.2 i hi' t hlt ht'
    intro hbad
    apply hyb (t-M)
    rw [Nat.sub_add_cancel (le_of_not_gt hlt)]
    exact bad_mono hi' hbad
  · simpa only [Rat.cast_def] using window_mem_iff.mp hy

theorem prescribed_of_typical {d : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hg : ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → Typical d w x) : PrescribedPoint d w := by
  have hG : {x | Typical d w x}.Nonempty := by
    have hv : 0 < volume (Ioo (0:ℝ) 1) := by simp [Real.volume_Ioo]
    obtain ⟨x,hx,hy⟩ := (frequently_ae_iff.mpr hv.ne').and_eventually hg |>.exists
    exact ⟨x,hy hx⟩
  exact prescribed_of_extension hw hG (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    (extend_stage hw hg)


theorem spectrum_of_local_estimates
    (h : ∀ d : ℕ, 1 ≤ d → ∀ w : ℝ, d ≤ w →
      ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → Typical d w x) :
    SpectrumProblem :=
  spectrum_of_prescribed fun d hd w hw =>
    prescribed_of_typical ((Nat.cast_nonneg d).trans hw) (h d hd w hw)

end BLSpectrum
