module
public import BLSpectrum.Statement
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
open Filter
namespace BLSpectrum

theorem box_approx (d M : ℕ) (hM : 0 < M) (x : ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^d ∧ ∀ i : ℕ, 1 ≤ i → i ≤ d →
      ∃ p : ℤ, |(q : ℝ) * x^i - (p : ℝ)| ≤ 1 / (M : ℝ) := by
  have h : 0 < (M : ℝ) := by exact_mod_cast hM
  let f : Fin (M^d+1) → Fin d → Fin M := fun j i =>
    ⟨⌊Int.fract ((j.val : ℝ) * x^(i.val+1)) * M⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) h.le)]
      exact mul_lt_of_lt_one_left h (Int.fract_lt_one _)⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hba : b < a generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (le_of_not_gt hba) hab)
  refine ⟨a.val - b.val, Nat.sub_pos_of_lt hba, by omega, ?_⟩
  intro i hi hid
  have hg := congrArg Fin.val (congrFun he (⟨i-1,by omega⟩ : Fin d))
  simp only [f, Nat.sub_add_cancel hi] at hg
  let X := (a.val : ℝ) * x^i
  let Y := (b.val : ℝ) * x^i
  change ⌊Int.fract X * M⌋₊ = ⌊Int.fract Y * M⌋₊ at hg
  have h₁ := Nat.floor_le (mul_nonneg (Int.fract_nonneg X) h.le)
  have h₂ := Nat.lt_floor_add_one (Int.fract X * M)
  rw [hg] at h₁ h₂
  have h₃ := Nat.floor_le (mul_nonneg (Int.fract_nonneg Y) h.le)
  have h₄ := Nat.lt_floor_add_one (Int.fract Y * M)
  refine ⟨⌊X⌋ - ⌊Y⌋, ?_⟩
  rw [le_div_iff₀ h, ← abs_of_pos h, ← abs_mul, Nat.cast_sub (Fin.le_def.mp hba.le),
    Int.cast_sub]
  have h₅ : |Int.fract X * M - Int.fract Y * M| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [h₁,h₄], by linarith only [h₂,h₃]⟩
  convert h₅ using 2
  simp only [X,Y,Int.fract]
  ring

theorem universal_lower {d : ℕ} (hd : 1 ≤ d) (x : ℝ) (hx : Transcendental ℚ x) :
    Frequent d x (1 / (d : ℝ)) := by
  intro Q
  have hv : ∀ᶠ M : ℕ in atTop, ∀ q ∈ Set.Icc 1 Q,
      1 / (M : ℝ) < |(q : ℝ) * x - round ((q : ℝ) * x)| := by
    refine (eventually_all_finite (Set.finite_Icc 1 Q)).mpr ?_
    intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq.1)
    have hn : (q : ℝ) * x ≠ round ((q : ℝ) * x) := by
      intro he
      apply hx.irrational.ne_rational (round ((q : ℝ) * x)) q
      push_cast
      exact (eq_div_iff hq'.ne').mpr ((mul_comm ..).trans he)
    exact tendsto_one_div_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hn)))
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop 0).and hv).exists
  obtain ⟨q,hq,hqM,h⟩ := box_approx d M hM x
  have hQ : Q < q := by
    by_contra! hle
    obtain ⟨p,hp⟩ := h 1 le_rfl hd
    rw [pow_one] at hp
    exact (hm q ⟨hq,hle⟩).not_ge ((round_le _ p).trans hp)
  refine ⟨q,hQ,fun i hi hid => ?_⟩
  obtain ⟨p,hp⟩ := h i hi hid
  refine ⟨p,hp.trans ?_⟩
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hg : (q : ℝ) ≤ (M : ℝ)^d := by exact_mod_cast hqM
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) hg (by simp))
  rw [← Real.rpow_natCast_mul (by positivity), mul_neg,
    mul_one_div_cancel hdp.ne', Real.rpow_neg (by positivity), Real.rpow_one, one_div]
end BLSpectrum
