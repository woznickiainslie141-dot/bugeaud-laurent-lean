module
public import BLSpectrum.Factoring
public import BLSpectrum.Typical
@[expose] public section
open Filter Set Polynomial MeasureTheory
namespace BLSpectrum
noncomputable section
variable {n d : ℕ} {x w η : ℝ} {z : ℚ}

theorem value_Lipschitz {a : Fin (d+1) → ℤ} {H y : ℝ} (hH : 0 ≤ H)
    (h : Small a H) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value a x - value a y| ≤ (↑(d+1 : ℕ) : ℝ) * (H * (|x-y| * d)) := by
  unfold value
  rw [← Finset.sum_sub_distrib]
  apply sum_bound
  intro i
  rw [← mul_sub,abs_mul]
  apply mul_le_mul (h i) _ (abs_nonneg _) hH
  refine (abs_pow_sub_pow_le x y i.val).trans ?_
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (max_le hx hy))).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (abs_nonneg _)

theorem high_at_typical {A ν : ℝ} (hw : 0 ≤ w) (ha : 0 < A) (hν : 0 < ν)
    (hx : PolyAvoid d x w) :
    ∀ᶠ t : ℕ in atTop, ∀ l : ℝ, 0 ≤ l → l ≤ A*t → ∀ a : Fin (d+1) → ℤ,
      a ≠ 0 → Small a ((↑(d+1 : ℕ) : ℝ)*Real.exp l) →
      2 * Real.exp (-w*l-ν*t) ≤ |value a x| := by
  let η := ν / (4*A)
  have hp : 0 < η := by unfold η; positivity
  have he : η*A = ν/4 := by unfold η; field_simp
  let δ := ν / (4*(w+η))
  have hd : 0 < δ := by unfold δ; positivity
  have he' : (w+η)*δ = ν/4 := by unfold δ; field_simp
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hx (w+η) (by linarith))
  filter_upwards [(exp_grows hd).eventually (eventually_ge_atTop K),
    (exp_grows hd).eventually (eventually_ge_atTop (↑(d+1 : ℕ) : ℝ)),
    linear_budget (show 0 < ν/2 by positivity) (Real.log 2)] with t ht ht' ht''
  intro l hl hl' a hn hs
  have hh : Small a (Real.exp (δ*t+l)) := by
    rw [Real.exp_add]
    exact fun i => (hs i).trans (mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le)
  have hm := hK _ (ht.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hl))) a hn hh
  refine le_trans ?_ hm.le
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl' hp.le,congrArg (fun b : ℝ => b*t) he,
    congrArg (fun b : ℝ => b*t) he']

theorem large_window {A ν : ℝ} (hw : 0 ≤ w) (ha : 0 < A) (hν : 0 < ν)
    (hx : PolyAvoid d x w) (hbx : |x| ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 →
      |x-z| < 1/(z.den:ℝ)^2 → B*t ≤ Real.log z.den →
      WindowBound (d+1) w (A*t) (ν*t) ((z:ℝ)-(z.den:ℝ)^(-(w+1)))
        ((z:ℝ)+(z.den:ℝ)^(-(w+1))) := by
  let B := (w+1)*A+ν+1
  let m := (↑(d+1 : ℕ) : ℝ)
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [high_at_typical hw ha hν hx,
    (exp_grows zero_lt_one).eventually (eventually_ge_atTop (m*m*d))] with t ht hconst
  intro z hz hz' hlog l hl hl' a hn hs
  have hden : (1:ℝ) ≤ z.den := by exact_mod_cast z.pos
  have hp : (0:ℝ) < z.den := by linarith
  have hr := Real.rpow_pos_of_pos hp (-(w+1))
  refine ⟨z,⟨by linarith,by linarith⟩,?_⟩
  have he : |x-z| ≤ Real.exp (-Real.log z.den) := by
    rw [Real.exp_neg, Real.exp_log hp,← one_div]
    exact hz'.le.trans (one_div_le_one_div_of_le hp (by nlinarith))
  have hdiff := value_Lipschitz (by positivity) hs hbx (show |(z:ℝ)| ≤ 1 by
    rw [abs_of_pos hz.1];exact hz.2.le)
  have hb : |value a x - value a z| ≤ Real.exp (-w*l-ν*t) := by
    apply hdiff.trans
    calc
      _ = (m*m*d) * (Real.exp l * |x-z|) := by unfold m; ring
      _ ≤ Real.exp (1*t) * (Real.exp l * Real.exp (-Real.log z.den)) := by
        apply mul_le_mul hconst _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
        unfold B at hlog
        linarith [mul_le_mul_of_nonneg_left hl' hw]
  have hh := abs_add_le (value a x - value a z) (value a z)
  rw [sub_add_cancel] at hh
  linarith [ht l hl hl' a hn hs]

theorem window_estimates (hw : d ≤ w) (hx : PolyAvoid d x w)
    (hi : x ∈ Ioo (0:ℝ) 1) (hc : CenterEstimates d x) : WindowEstimates d w x := by
  intro A ν ha hν
  obtain ⟨B,hb,hbig⟩ := large_window ((Nat.cast_nonneg d).trans hw) ha hν hx
    (by rw [abs_of_pos hi.1];exact hi.2.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbig
  obtain ⟨T,Q,hs⟩ := moderate_window hw ha hb hν hc
  refine ⟨max N T,Q,?_⟩
  intro z hq hz hz' t ht
  rcases le_total (B*t) (Real.log z.den) with e | e
  · exact hN t ((le_max_left ..).trans ht) z hz hz' e
  · exact hs z hq hz hz' t ((le_max_right ..).trans ht) e

theorem spectrum_of_centers
    (h : ∀ d : ℕ, 1 ≤ d → ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → CenterEstimates d x) :
    SpectrumProblem := by
  refine spectrum_of_windows fun d hd w hw => ?_
  filter_upwards [typical_evaluation hw,h d hd] with x hx hc
  exact fun hi => window_estimates hw (hx hi) hi (hc hi)
end
end BLSpectrum
