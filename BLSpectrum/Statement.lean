module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Algebraic.Basic

/-! Ordinary simultaneous approximation to consecutive powers.
The two open cuts in ExactOrder specify the supremum without presupposing
that the approximation inequality is achieved at the endpoint. -/

@[expose] public section

namespace BLSpectrum

def Frequent (d : ℕ) (x b : ℝ) : Prop :=
  ∀ Q : ℕ, ∃ q : ℕ, Q < q ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ d → ∃ p : ℤ, |(q : ℝ) * x ^ i - (p : ℝ)| ≤ (q : ℝ) ^ (-b)

def ExactOrder (d : ℕ) (x b : ℝ) : Prop :=
  (∀ t : ℝ, t < b → Frequent d x t) ∧
  (∀ t : ℝ, b < t → ¬ Frequent d x t)

def SpectrumProblem : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ x : ℝ, Transcendental ℚ x → Frequent d x (1 / (d : ℝ))) ∧
    (∀ b : ℝ, 1 / (d : ℝ) ≤ b →
      ∃ x : ℝ, Transcendental ℚ x ∧ ExactOrder d x b) ∧
    (∃ x : ℝ, Transcendental ℚ x ∧ ∀ t : ℝ, Frequent d x t)

theorem Frequent.mono {d : ℕ} {x b c : ℝ} (hb : Frequent d x b) (h : c ≤ b) :
    Frequent d x c := by
  intro Q
  obtain ⟨q, hq, hp⟩ := hb Q
  refine ⟨q, hq, ?_⟩
  intro i hi hid
  obtain ⟨p, hpi⟩ := hp i hi hid
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le Q) hq)
  exact ⟨p, hpi.trans (Real.rpow_le_rpow_of_exponent_le hq' (neg_le_neg h))⟩

end BLSpectrum
