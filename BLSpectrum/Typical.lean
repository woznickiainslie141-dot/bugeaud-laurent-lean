module
public import BLSpectrum.Local
public import BLSpectrum.Rates
@[expose] public section
open Set MeasureTheory Filter Matrix Polynomial
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {d : ℕ} {w : ℝ}

theorem ae_avoid {E : ℕ → Set ℝ} {f : ℕ → ℝ≥0∞}
    (hf : (∑' t, f t) ≠ ∞) (h : ∀ᶠ t in atTop, volume (E t) ≤ f t) :
    ∀ᵐ x : ℝ, ∀ᶠ t in atTop, x ∉ E t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let B := fun t => if N ≤ t then E t else ∅
  have hB : ∀ t, volume (B t) ≤ f t := by
    intro t
    unfold B
    split
    · exact hN t ‹_›
    · simp
  filter_upwards [ae_eventually_notMem (s := B)
    (ne_top_of_le_ne_top hf (ENNReal.tsum_le_tsum hB))] with x hx
  filter_upwards [hx,eventually_ge_atTop N] with t ht he
  simpa [B,he] using ht

def asPoly (a : Fin (d+1) → ℤ) : ℝ[X] := ∑ i, C (a i : ℝ) * X^i.val

theorem asPoly_degree (a : Fin (d+1) → ℤ) : (asPoly a).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact Nat.le_of_lt_succ i.isLt

theorem asPoly_eval (a : Fin (d+1) → ℤ) (x : ℝ) : (asPoly a).eval x = value a x := by
  simp [asPoly,eval_finsetSum,value]

theorem asPoly_coeff (a : Fin (d+1) → ℤ) (i : Fin (d+1)) :
    (asPoly a).coeff i.val = (a i : ℝ) := by
  simp [asPoly,finsetSum_coeff,Fin.val_inj]

theorem full_window (d : ℕ) {ν w : ℝ} (hw : 0 ≤ w) (hp : 0 < ν) (C' : ℝ) :
    ∀ᶠ t : ℕ in atTop, WindowBound (d+1) w (C'*t) (ν*t) 0 1 := by
  obtain ⟨K,hK,h⟩ := interpolation_bounds d
  filter_upwards [(exp_grows hp).eventually (eventually_ge_atTop K)] with t ht
  intro l hl _ a ha _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  obtain ⟨x,hx,he⟩ := h _ (asPoly_degree a) _ (Nat.le_of_lt_succ i.isLt)
  rw [asPoly_coeff,asPoly_eval] at he
  refine ⟨x,hx,?_⟩
  have h₁ : 1 ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  apply le_of_mul_le_mul_left _ hK
  apply le_trans _ (h₁.trans he)
  apply le_trans (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith [mul_nonneg hw hl]

theorem typical_evaluation (hw : d ≤ w) :
    ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → PolyAvoid d x w := by
  have hwp := (Nat.cast_nonneg d (α := ℝ)).trans hw
  have h (i : ℕ) : ∀ᵐ x : ℝ, ∀ᶠ t in atTop, x ∉ Ioo (0:ℝ) 1 ∩ bad d w i t := by
    let δ := slack i / (w+3)
    have hp : 0 < δ := div_pos (slack_pos i) (by linarith)
    have he : δ * (w+3) = slack i := div_mul_cancel₀ _ (by positivity)
    obtain ⟨f,hf,ht⟩ := bad_measure hw he hp
    refine ae_avoid hf ?_
    filter_upwards [ht,full_window d hwp hp (1+δ)] with t ht' h'
    simpa [Real.volume_Ioo] using ht' 0 1 zero_lt_one h'
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hmem
  refine tests_avoid hwp fun i => ?_
  filter_upwards [hx i] with t ht
  exact fun he => ht ⟨hmem,interior_subset he⟩

theorem ae_transcendental : ∀ᵐ x : ℝ, Transcendental ℚ x := by
  rw [ae_iff]
  simpa [Transcendental] using (Algebraic.countable ℚ ℝ).measure_zero volume

theorem spectrum_of_windows
    (h : ∀ d : ℕ, 1 ≤ d → ∀ w : ℝ, d ≤ w →
      ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → WindowEstimates d w x) : SpectrumProblem := by
  refine spectrum_of_local_estimates fun d hd w hw => ?_
  filter_upwards [ae_transcendental,typical_evaluation hw,h d hd w hw] with x hx he hv
  exact fun hi => ⟨hx,hi,he hi,local_tail hw (hv hi)⟩
end
end BLSpectrum
