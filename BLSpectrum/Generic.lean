module
public import BLSpectrum.Fixed
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

open scoped Topology
variable {ι : Type} [Fintype ι] {x : ℝ}

theorem rational_weights {w : ι → ℝ} (h : 0 < ∑ i, w i) :
    ∃ b : ι → ℚ, 0 < ∑ i, b i ∧ ∃ n : ℕ, ∀ i, (b i : ℝ) + slack n < w i := by
  let M : ℝ := Fintype.card ι
  have hm : 0 ≤ M := by unfold M; positivity
  let δ := (∑ i, w i) / (M+1)
  have hd : 0 < δ := div_pos h (by positivity)
  have he : δ*(M+1) = ∑ i, w i := div_mul_cancel₀ _ (by positivity)
  choose b hb hb' using fun i => exists_rat_btwn (show w i - δ < w i - δ/2 by linarith)
  obtain ⟨n,hn⟩ := slack_small (show (0:ℝ) < δ/2 by positivity)
  refine ⟨b,?_,n,fun i => by linarith [hb' i]⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).le)
  rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hpos : (0:ℝ) < ∑ i, (b i : ℝ) := lt_of_lt_of_le (by unfold M at he; linarith) hsum
  exact_mod_cast hpos

theorem round_weight {s u : ℕ → ℝ} {w b c : ℝ} (hs : Tendsto s atTop atTop)
    (hu : Tendsto u atTop (𝓝 w)) (hb : b + c < w) :
    ∀ᶠ n in atTop, b * ⌊s n⌋₊ + -(u n) * s n ≤ -c * ⌊s n⌋₊ := by
  have ht : Tendsto (fun n => (b+c)*((⌊s n⌋₊:ℝ) / s n)) atTop (𝓝 (b+c)) := by
    simpa using (tendsto_nat_floor_div_atTop.comp hs).const_mul (b+c)
  filter_upwards [ht.eventually_lt hu hb,hs.eventually (eventually_gt_atTop 0)] with n hn hp
  rw [← mul_div_assoc,div_lt_iff₀ hp] at hn
  linarith

theorem fixed_sequence {A : System m} (hx : Regular x) (ha : (realized A x).det ≠ 0)
    {s : ℕ → ℝ} {u : ℕ → Fin m → ℝ} {w : Fin m → ℝ} {Y : ℕ → Fin m → ℤ}
    (hs : Tendsto s atTop atTop) (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (w i)))
    (hw : 0 < ∑ i, w i)
    (hY : ∀ᶠ n in atTop, ∀ i, |rowAt A x (Y n) i| ≤ Real.exp (-u n i * s n)) :
    ∃ p : Fin m → ℤ, p ≠ 0 ∧ ∀ᶠ n in atTop, p ⬝ᵥ Y n = 0 := by
  obtain ⟨b,hb,r,hr⟩ := rational_weights hw
  obtain ⟨p,hp,h⟩ := hx m A b r ha hb
  refine ⟨p,hp,?_⟩
  filter_upwards [hY, (tendsto_nat_floor_atTop.comp hs).eventually h,
    eventually_all.mpr (fun i => round_weight hs (hu i) (hr i))] with n hn h' he
  apply h' (Y n)
  intro i
  rw [weighted_row, abs_mul,abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (hn i) (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (he i)

theorem generic_relation [DecidableEq ι] {A : Matrix ι ι ℤ[X]}
    (hx : Regular x) (ha : (A.map (fun p => Pev p x)).det ≠ 0)
    {s : ℕ → ℝ} {u : ℕ → ι → ℝ} {w : ι → ℝ} {Y : ℕ → ι → ℤ}
    (hs : Tendsto s atTop atTop) (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (w i)))
    (hw : 0 < ∑ i, w i)
    (hY : ∀ᶠ n in atTop, ∀ i, |rowAt A x (Y n) i| ≤ Real.exp (-u n i * s n)) :
    ∃ p : ι → ℤ, p ≠ 0 ∧ ∀ᶠ n in atTop, p ⬝ᵥ Y n = 0 := by
  let e := (Fintype.equivFin ι).symm
  let B := A.submatrix e e
  have he : (realized B x).det ≠ 0 := by
    change ((A.map (fun p => Pev p x)).submatrix e e).det ≠ 0
    rwa [det_submatrix_equiv_self]
  have hr : ∀ᶠ n in atTop, ∀ i, |rowAt B x (Y n ∘ e) i| ≤ Real.exp (-u n (e i)*s n) := by
    filter_upwards [hY] with n hn
    intro i
    have h : rowAt B x (Y n ∘ e) i = rowAt A x (Y n) (e i) :=
      e.sum_comp (fun j => Pev (A (e i) j) x * (Y n j : ℝ))
    rw [h]
    exact hn _
  obtain ⟨p,hp,h⟩ := fixed_sequence (u := fun n i => u n (e i)) (w := w ∘ e)
    hx he hs (fun i => hu _) (by simpa [Function.comp_def,e.sum_comp] using hw) hr
  refine ⟨p ∘ e.symm, fun heq => hp (funext fun i => ?_),?_⟩
  · simpa using (congrFun heq (e i))
  filter_upwards [h] with n hn
  rw [dotProduct,← e.sum_comp]
  simpa [dotProduct] using hn
end
end BLSpectrum
