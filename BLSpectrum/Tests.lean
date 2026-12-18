module
public import BLSpectrum.Graph
@[expose] public section
open Filter Set Topology
namespace BLSpectrum

variable {d : ℕ} {x w : ℝ}

noncomputable def slack (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem slack_pos (i : ℕ) : 0 < slack i := by unfold slack; positivity

theorem slack_small {r : ℝ} (hr : w < r) : ∃ i, w + slack i < r := by
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (sub_pos.mpr hr))).exists
  exact ⟨i,by unfold slack; linarith⟩

theorem small_finite (n : ℕ) (H : ℝ) : {a : Fin n → ℤ | Small a H}.Finite := by
  refine (Set.Finite.pi' (κ := fun _ : Fin n => ℤ)
    (fun _ => Set.finite_Icc ⌈-H⌉ ⌊H⌋)).subset ?_
  intro a ha i
  exact ⟨Int.ceil_le.mpr (abs_le.mp (ha i)).1, Int.le_floor.mpr (abs_le.mp (ha i)).2⟩

def bad (d : ℕ) (w : ℝ) (i t : ℕ) : Set ℝ :=
  {x | ∃ a : Fin (d+1) → ℤ, a ≠ 0 ∧ Small a (Real.exp t) ∧
    |value a x| ≤ Real.exp (-(w + slack i) * t)}

theorem continuous_value {n : ℕ} (a : Fin n → ℤ) : Continuous (value a) := by
  unfold value
  fun_prop

theorem bad_closed (d : ℕ) (w : ℝ) (i t : ℕ) : IsClosed (bad d w i t) := by
  let S := {a : Fin (d+1) → ℤ | a ≠ 0 ∧ Small a (Real.exp t)}
  have fs : S.Finite := (small_finite (d+1) (Real.exp t)).subset fun _ h => h.2
  have e : bad d w i t = ⋃ a ∈ S, {y | |value a y| ≤ Real.exp (-(w + slack i) * t)} := by
    ext y
    simp only [bad,S,mem_ofPred_eq,mem_iUnion, exists_prop, and_assoc]
  rw [e]
  exact fs.isClosed_biUnion fun a _ => isClosed_le (continuous_value a).abs continuous_const

theorem weak_limit_bound {i t : ℕ} (h : x ∉ interior (bad d w i t))
    (a : Fin (d+1) → ℤ) (ha : a ≠ 0) (hs : Small a (Real.exp t)) :
    Real.exp (-(w + slack i) * t) ≤ |value a x| := by
  by_contra! hlt
  apply h
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_lt (continuous_value a).abs
      (continuous_const (y := Real.exp (-(w + slack i) * t)))).mem_nhds hlt) ?_)
  exact fun y hy => ⟨a, ha,hs,le_of_lt hy⟩

theorem tests_avoid (hw : 0 ≤ w)
    (h : ∀ i, ∀ᶠ t in atTop, x ∉ interior (bad d w i t)) :
    PolyAvoid d x w := by
  intro r hr
  obtain ⟨i,hi⟩ := slack_small hr
  let u := w + slack i
  have hu : 0 < u := add_pos_of_nonneg_of_pos hw (slack_pos i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h i)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (N : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (u / (r-u)))] with H hH hlog hgap
  intro a ha hs
  have hp : 0 < H := by linarith
  let t := ⌈Real.log H⌉₊
  have ht : Real.log H ≤ t := Nat.le_ceil _
  have ht' : (t : ℝ) < Real.log H + 1 := Nat.ceil_lt_add_one (Real.log_nonneg hH)
  have htN : N ≤ t := by exact_mod_cast hlog.trans ht
  have hHe : H ≤ Real.exp t := by simpa [Real.exp_log hp] using Real.exp_le_exp.mpr ht
  refine lt_of_lt_of_le ?_ (weak_limit_bound (hN t htN) a ha (fun k => (hs k).trans hHe))
  rw [Real.rpow_def_of_pos hp, Real.exp_lt_exp]
  change Real.log H * -r < -u * t
  have hg := (div_lt_iff₀ (show 0 < r-u from sub_pos.mpr hi)).mp hgap
  linarith [mul_lt_mul_of_pos_left ht' hu]

theorem tests_start {G : Set ℝ} (h : ∀ x ∈ G, PolyAvoid d x w) :
    Starts G (bad d w) := by
  intro x hx i
  have hl := h x hx (w + slack i) (lt_add_of_pos_right w (slack_pos i))
  filter_upwards [(Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually hl]
    with t ht
  rintro ⟨a,ha,hs,hle⟩
  have hh : Real.exp (t : ℝ) ^ (-(w + slack i)) < |value a x| := ht a ha hs
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm] at hh
  exact hh.not_ge hle

theorem prescribed_of_extension {G : Set ℝ} (hw : 0 ≤ w) (hG : G.Nonempty)
    (hg : ∀ x ∈ G, Transcendental ℚ x ∧ x ∈ Ioo (0 : ℝ) 1 ∧ PolyAvoid d x w)
    (he : ExtendTests G (bad d w) (w+1)) : PrescribedPoint d w := by
  obtain ⟨x,ht,hx,hr,h⟩ := graph_selection hG (fun x h => ⟨(hg x h).1, (hg x h).2.1⟩)
    (tests_start fun x h => (hg x h).2.2) he
  exact ⟨x,ht,hx,hr,tests_avoid hw h⟩

end BLSpectrum
