module
public import BLSpectrum.Mixed
public import BLSpectrum.Rates
@[expose] public section
open Set MeasureTheory Filter Matrix
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {d : ℕ} {w δ : ℝ}

def WindowEstimates (d : ℕ) (w x : ℝ) : Prop :=
  ∀ C ν : ℝ, 0 < C → 0 < ν → ∃ T Q : ℕ,
    ∀ z : ℚ, Q ≤ z.den → (z : ℝ) ∈ Ioo (0:ℝ) 1 → |x-z| < 1 / (z.den : ℝ)^2 →
    ∀ t ≥ T, WindowBound (d+1) w (C*t) (ν*t)
      ((z : ℝ) - (z.den : ℝ)^(-(w+1))) ((z : ℝ) + (z.den : ℝ)^(-(w+1)))

theorem bad_short {i t : ℕ} {x : ℝ} (hδ : δ * (w+3) = slack i)
    (hx : x ∈ bad d w i t) :
    ∃ v : Fin (d+1) → ℤ, v ≠ 0 ∧
      ∀ j, |(mixed (d+1) ((1+δ)*t) ((w+1)*((1+δ)*t)+2*(δ*t)) x *ᵥ vec v) j| ≤
        Real.exp (-δ*t) := by
  obtain ⟨v,hv,hs,h⟩ := hx
  refine ⟨v,hv,?_⟩
  let N := (1+δ)*t
  let Z := (w+1)*N+2*(δ*t)
  intro j
  cases j with
  | none =>
    have e : (mixed (d+1) N Z x *ᵥ vec v) none =
        Real.exp (-N) * Real.exp Z * value v x := by
      rw [← eval_dot]
      simp [mixed,scaleRows,dilation,mulVec,dotProduct,raw,evalRow,Finset.mul_sum,mul_assoc]
    rw [e,abs_mul,abs_of_pos (by positivity : 0 < Real.exp (-N) * Real.exp Z)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_add,← hδ]
    unfold Z N
    congr 1
    ring
  | some j =>
    have e : (mixed (d+1) N Z x *ᵥ vec v) (some j) = Real.exp (-N) * (v j : ℝ) := by
      simp [mixed,scaleRows,dilation,mulVec,dotProduct,raw,vec,mul_ite,ite_mul]
    rw [e,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hs j) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    unfold N
    congr 1
    ring


theorem bad_measure {i : ℕ} (hw : d ≤ w) (hδ : δ * (w+3) = slack i) (hp : 0 < δ) :
    ∃ f : ℕ → ℝ≥0∞, (∑' t, f t) ≠ ∞ ∧ ∀ᶠ t : ℕ in atTop,
      ∀ a b : ℝ, a < b → WindowBound (d+1) w ((1+δ)*t) (δ*t) a b →
      volume (Ioo a b ∩ bad d w i t) ≤ f t * volume (Ioo a b) := by
  obtain ⟨f,hf,ht⟩ := summable_nondivergence (d+1) ((d+1)*(d+1)) hp
  refine ⟨f,hf,?_⟩
  filter_upwards [ht,(exp_grows hp).eventually (eventually_ge_atTop ((↑(d+1 : ℕ) : ℝ)))]
    with t ht' hg
  intro a b hab h
  have hd : (↑(d+1 : ℕ) : ℝ) ≤ w+1 := by push_cast; linarith
  exact ht' _ _ a b _ hab (degree_mixed _ _ _) (window_minors hab hd hg h)
    (measurableSet_Ioo.inter (bad_closed ..).measurableSet)
    (inter_subset_left.trans Ioo_subset_Icc_self) (fun _ hy => bad_short hδ hy.2)

theorem local_tail {x : ℝ} (hw : d ≤ w) (h : WindowEstimates d w x) : LocalTail d w x := by
  intro i
  have hw' := (Nat.cast_nonneg d (α := ℝ)).trans hw
  let δ := slack i / (w+3)
  have hp : 0 < δ := div_pos (slack_pos i) (by linarith)
  have he : δ * (w+3) = slack i := div_mul_cancel₀ _ (by positivity)
  obtain ⟨f,hf,ht⟩ := bad_measure hw he hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  obtain ⟨T,Q,hQ⟩ := h (1+δ) δ (by positivity) hp
  refine ⟨f,max N T,Q,hf,?_⟩
  intro z hz hz' hzx t ht'
  have hden : (0 : ℝ) < z.den := by exact_mod_cast z.pos
  apply hN t ((le_max_left ..).trans ht')
  · linarith [Real.rpow_pos_of_pos hden (-(w+1))]
  · exact hQ z hz hz' hzx t ((le_max_right ..).trans ht')

end
end BLSpectrum
