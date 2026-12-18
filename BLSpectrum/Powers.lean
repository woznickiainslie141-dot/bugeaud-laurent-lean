module
public import BLSpectrum.Statement
public import Mathlib.NumberTheory.Transcendental.Liouville.Residual
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
open Filter
namespace BLSpectrum

def RationalHits (x s : ℝ) : Prop :=
  ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, |x - (p : ℝ) / q| ≤ (q : ℝ) ^ (-s)

theorem power_transfer {d : ℕ} (hd : 1 ≤ d) {x s t : ℝ} (hx : |x| ≤ 1)
    (hs : 0 ≤ s) (h : RationalHits x s) (ht : (d : ℝ) * (1 + t) < s) :
    Frequent d x t := by
  intro Q
  have hv : ∀ᶠ q : ℕ in atTop, (d : ℝ) * 2^d ≤ (q : ℝ) ^ (s - d * (1 + t)) :=
    ((tendsto_rpow_atTop (sub_pos.mpr ht)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨q, ⟨p, hp⟩, hq, hpow⟩ :=
    (Filter.Frequently.and_eventually h ((eventually_gt_atTop Q).and hv)).exists
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast show 1 ≤ q by omega
  have hpos : 0 < (q : ℝ) := by linarith
  have hz : |(p : ℝ) / q| ≤ 2 := by
    have hl : (q : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq' (by linarith)
    rw [abs_le] at hp hx ⊢
    constructor <;> linarith
  refine ⟨q ^ d, hq.trans_le (Nat.le_self_pow (by omega) _), ?_⟩
  intro i _ hi
  refine ⟨(q : ℤ)^(d-i) * p^i, ?_⟩
  have hzpow : (q : ℝ)^d * ((p : ℝ)/q)^i = (q : ℝ)^(d-i) * (p : ℝ)^i := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (by positivity)]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]
  push_cast
  rw [← hzpow, ← mul_sub, abs_mul, abs_of_pos (pow_pos hpos _)]
  calc
    _ ≤ (q : ℝ)^d * ((q : ℝ)^(-s) * d * 2^d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_pow_sub_pow_le x ((p : ℝ)/q) i).trans ?_
      have hm : max |x| |(p : ℝ)/q| ≤ 2 := max_le (by linarith) hz
      have he : i-1 ≤ d := by omega
      gcongr
      exact (pow_le_pow_left₀ (by positivity) hm _).trans (pow_le_pow_right₀ (by norm_num) he)
    _ = (q : ℝ)^d * ((q : ℝ)^(-s) * (d * 2^d)) := by ring
    _ ≤ (q : ℝ)^d * ((q : ℝ)^(-s) * (q : ℝ)^(s - d * (1 + t))) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast_mul hpos.le, ← Real.rpow_natCast,
        ← Real.rpow_add hpos]
      congr 1
      ring

theorem infinite_order {d : ℕ} (hd : 1 ≤ d) :
    ∃ x : ℝ, Transcendental ℚ x ∧ ∀ t : ℝ, Frequent d x t := by
  obtain ⟨x, hl, hx⟩ := dense_liouville.exists_between (show (0:ℝ) < 1 by norm_num)
  change Liouville x at hl
  refine ⟨x, fun h ↦ hl.transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h), ?_⟩
  intro t
  let s := |(d : ℝ) * (1+t)| + 1
  refine power_transfer hd (by rw [abs_of_pos hx.1]; exact hx.2.le)
    (s := s) (by unfold s; positivity) ?_ (lt_add_of_le_of_pos (le_abs_self _) zero_lt_one)
  exact ((hl.liouvilleWith (s+1)).frequently_lt_rpow_neg (show s < s+1 by linarith)).mono
    fun _ ⟨p, _, h⟩ ↦ ⟨p, h.le⟩
end BLSpectrum
