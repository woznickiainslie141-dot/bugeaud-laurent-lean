module
public import BLSpectrum.Nondivergence
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
@[expose] public section
open Filter MeasureTheory Set Matrix
open scoped ENNReal
namespace BLSpectrum

theorem exp_grows {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (a*n)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem eventually_mul_exp_lt {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, C * Real.exp (a*t) < Real.exp (b*t) := by
  filter_upwards [(exp_grows (sub_pos.mpr h)).eventually (eventually_gt_atTop C)] with t ht
  refine (mul_lt_mul_of_pos_right ht (Real.exp_pos _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem exp_sum {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a*n)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  simp_rw [mul_comm (-a),Real.exp_nat_mul]
  exact h

theorem summable_nondivergence (m D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f : ℕ → ℝ≥0∞, (∑' t, f t) ≠ ∞ ∧
      ∀ᶠ t : ℕ in atTop, ∀ (R : Type) [Fintype R] [Nonempty R]
        (g : ℝ → Matrix R (Fin m) ℝ) (a b : ℝ) (S : Set ℝ),
        a < b → MinorsDegree g D → LargeMinors g a b →
        MeasurableSet S → S ⊆ Icc a b →
        (∀ x ∈ S, ∃ v : Fin m → ℤ, v ≠ 0 ∧ ∀ i, |(g x *ᵥ vec v) i| ≤ Real.exp (-c*t)) →
        volume S ≤ f t * volume (Ioo a b) := by
  let α := c / (D+2)
  have ha : 0 < α := by unfold α; positivity
  have he : α * (D+2) = c := div_mul_cancel₀ _ (by positivity)
  let b := -α * (D+1 : ℝ)
  have h₁ : -c < b := by unfold b; linarith
  have h₂ : b < -α * (D:ℝ) := by unfold b; linarith
  let F (t : ℕ) := (4:ℝ)^(m+1) * (2*(D+1 : ℝ) * Real.exp (-α*t))
  have hs : Summable F := ((exp_sum ha).mul_left (2*(D+1:ℝ))).mul_left _
  refine ⟨fun t => ENNReal.ofReal (F t), ?_, ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by unfold F; positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [eventually_mul_exp_lt h₁ (m+1), eventually_mul_exp_lt h₂ (D+1)]
    with t ht ht'
  intro R _ _ g l r S hl hpoly hbig hS hsub hsmall
  have hb : Real.exp (b*t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (h₂.le.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (by positivity)
  have hp : (D+1:ℝ) * Real.exp (b*t) < Real.exp (-α*t)^D := by
    rw [← Real.exp_nat_mul,show (D:ℝ)*(-α*t) = -α * D * t by ring]
    exact ht'
  exact interval_nondivergence hl (Real.exp_pos _).le ht hb (Real.exp_pos _) hp
    hpoly hbig hS hsub hsmall
end BLSpectrum
