module
public import BLSpectrum.Powers
public import BLSpectrum.Dirichlet
public import BLSpectrum.Relation

@[expose] public section
namespace BLSpectrum

def PrescribedPoint (d : ℕ) (w : ℝ) : Prop :=
  ∃ x : ℝ, Transcendental ℚ x ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
    RationalHits x (w+1) ∧ PolyAvoid d x w

theorem finite_order {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 1 / (d : ℝ) ≤ b)
    (hp : PrescribedPoint d (d * (1+b) - 1)) :
    ∃ x : ℝ, Transcendental ℚ x ∧ ExactOrder d x b := by
  obtain ⟨x,ht,hx,hl,hu⟩ := hp
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' := le_trans (by positivity : (0:ℝ) ≤ 1/d) hb
  have ha : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
  rw [sub_add_cancel] at hl
  refine ⟨x,ht,fun t h => power_transfer hd ha (by positivity) hl ?_,
    fun t h => upper_transfer hd ha hu (hb'.trans h.le) ?_⟩
  · exact mul_lt_mul_of_pos_left (by linarith) hdp
  · exact sub_lt_sub_right (mul_lt_mul_of_pos_left (by linarith) hdp) _

theorem spectrum_of_prescribed
    (p : ∀ d : ℕ, 1 ≤ d → ∀ w : ℝ, d ≤ w → PrescribedPoint d w) :
    SpectrumProblem := by
  intro d hd
  refine ⟨universal_lower hd, fun b hb => finite_order hd hb (p d hd _ ?_), infinite_order hd⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  linarith [(div_le_iff₀ hd').mp hb]

end BLSpectrum
