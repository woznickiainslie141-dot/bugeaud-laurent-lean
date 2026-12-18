module
public import BLSpectrum.Weighted
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

def Slow (A : System m) (b : Fin m → ℚ) (W : VSpace m) : Prop :=
  ∀ I, block A (chosen W) I ≠ 0 → wt b I ≤ 0

theorem full_fast {A : System m} {b : Fin m → ℚ} {x : ℝ}
    (hx : (realized A x).det ≠ 0) (hb : 0 < ∑ i, b i)
    {B : Frame m k} (h : Free B) (hk : k = m) :
    ∃ I, block A B I ≠ 0 ∧ 0 < wt b I := by
  subst k
  exact ⟨id,full_block hx h,hb⟩

theorem maximal_slow {A : System m} {b : Fin m → ℚ} {x : ℝ}
    (hx : (realized A x).det ≠ 0) (hb : 0 < ∑ i, b i) :
    ∃ W : VSpace m, RationalSpace W ∧ finrank ℝ W < m ∧ Slow A b W ∧
      ∀ V, RationalSpace V → W < V → ∃ I, block A (chosen V) I ≠ 0 ∧ 0 < wt b I := by
  classical
  let P (n : ℕ) := ∃ V : VSpace m, RationalSpace V ∧ Slow A b V ∧ finrank ℝ V = n
  let s := (Finset.range (m+1)).filter P
  have mem (V : VSpace m) (hv : RationalSpace V) (hs : Slow A b V) :
      finrank ℝ V ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (ambient_dim V)),V,hv,hs,rfl⟩
  have hs : s.Nonempty := by
    refine ⟨_,mem _ (rational_bot m) ?_⟩
    intro I _
    have : IsEmpty (Fin (finrank ℝ (⊥ : VSpace m))) := by simp
    simp [wt]
  obtain ⟨n,hn,hmax⟩ := s.exists_max_image id hs
  obtain ⟨W,hw,hw',he⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨W,hw,lt_of_le_of_ne (ambient_dim W) ?_,hw',?_⟩
  · intro heq
    obtain ⟨I,hI,hp⟩ := full_fast hx hb (chosen_rep hw).2 heq
    exact hp.not_ge (hw' I hI)
  intro V hv hlt
  by_contra! h
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
    ((hmax _ (mem V hv h) : finrank ℝ V ≤ n).trans he.ge)

theorem integer_normal {V : VSpace m} (hV : RationalSpace V) (hd : finrank ℝ V < m) :
    ∃ p : Fin m → ℤ, p ≠ 0 ∧ ∀ a : Fin m → ℤ, vec a ∈ V → p ⬝ᵥ a = 0 := by
  let B := chosen V
  have hn : ¬Function.Injective (fun p => p ᵥ* B) := by
    intro h
    have he := (vecMul_injective_iff.mp h).fintype_card_le_finrank
    rw [finrank_pi,Fintype.card_fin,Fintype.card_fin] at he
    exact hd.not_ge he
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u,v,he,hne⟩ := hn
  let p := u-v
  have hp : p ᵥ* B = 0 := by rw [show p = u-v by rfl,sub_vecMul,he,sub_self]
  have hpr : vec p ᵥ* realMat B = 0 := by
    ext j
    have h := congrFun hp j
    simp only [vecMul,dotProduct,Pi.zero_apply] at h
    simp only [vecMul,dotProduct,vec,realMat,Matrix.map_apply,Pi.zero_apply]
    exact_mod_cast h
  refine ⟨p,sub_ne_zero.mpr hne,fun a ha => ?_⟩
  have ha' : vec a ∈ LinearMap.range (realMat B).mulVecLin := by
    rw [range_mulVecLin]
    change vec a ∈ space (chosen V)
    rwa [(chosen_rep hV).1]
  obtain ⟨w,hw⟩ := ha'
  have hz : vec p ⬝ᵥ vec a = 0 := by
    rw [← hw,mulVecLin_apply,dotProduct_mulVec,hpr,zero_dotProduct]
  simp only [dotProduct,vec] at hz
  unfold dotProduct
  exact_mod_cast hz


theorem Pev_continuous (P : ℤ[X]) : Continuous (Pev P) :=
  (P.map (Int.castRingHom ℝ)).continuous

theorem slow_bound [NeZero m] {A : System m} {b : Fin m → ℚ} {W : VSpace m}
    (hs : Slow A b W) : ∃ T : ℝ, 0 < T ∧
      ∀ t, ∀ y ∈ Icc (0:ℝ) 1, planeSize (weighted A b t y) W ≤ T := by
  classical
  let f (I : Fin (finrank ℝ W) → Fin m) := fun y => |Pev (block A (chosen W) I) y|
  have h (I) := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (show Continuous (f I) from (Pev_continuous _).abs).continuousOn
  choose z _ hz using h
  obtain ⟨J,_,hJ⟩ := Finset.univ.exists_max_image (fun I => f I (z I)) Finset.univ_nonempty
  refine ⟨max 1 (f J (z J)), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun t y hy => ?_⟩
  apply size_le
  intro I
  rw [weighted_minor,abs_mul,abs_of_pos (Real.exp_pos _)]
  by_cases hi : block A (chosen W) I = 0
  · simp [hi,Pev]
  have he : Real.exp ((wt b I : ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hs I hi) (by positivity))
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans ((hz I hy).trans
    ((hJ I (Finset.mem_univ _)).trans (le_max_right ..)))

theorem uniform_Pev (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℤ[X], P.natDegree ≤ D → P ≠ 0 →
      ∃ y ∈ Icc (0:ℝ) 1, 1 ≤ K * |Pev P y| := by
  obtain ⟨K,hK,h⟩ := interpolation_bounds D
  refine ⟨K,hK,fun P hd hp => ?_⟩
  obtain ⟨y,hy,hle⟩ := h (P.map (Int.castRingHom ℝ)) (natDegree_map_le.trans hd) _ hd
  rw [coeff_map,Int.coe_castRingHom,coeff_natDegree] at hle
  exact ⟨y,hy,le_trans (by exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp) : (1:ℝ) ≤ |(P.leadingCoeff : ℝ)|) hle⟩

theorem ev_wt (b : Fin m → ℚ) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ k ≤ m, ∀ I : Fin k → Fin m, 0 < wt b I →
      C ≤ Real.exp ((wt b I : ℝ) * t) := by
  apply (eventually_all_finite (finite_Iic m)).mpr
  intro k _
  apply eventually_all.mpr
  intro I
  by_cases h : 0 < wt b I
  · filter_upwards [(exp_grows (by exact_mod_cast h : (0:ℝ) < wt b I)).eventually
      (eventually_ge_atTop C)] with t ht using fun _ => ht
  exact Eventually.of_forall fun _ h' => absurd h' h


theorem fast_bound [NeZero m] {A : System m} {b : Fin m → ℚ} {W : VSpace m}
    (hf : ∀ V, RationalSpace V → W < V → ∃ I, block A (chosen V) I ≠ 0 ∧ 0 < wt b I)
    (T : ℝ) (hT : 0 < T) :
    ∀ᶠ t : ℕ in atTop, ∀ V, RationalSpace V → W < V →
      ∃ y ∈ Icc (0:ℝ) 1, T ≤ planeSize (weighted A b t y) V := by
  obtain ⟨D,hD⟩ := system_degree A
  obtain ⟨K,_,h⟩ := uniform_Pev (m*D)
  filter_upwards [ev_wt b (T*K)] with t ht
  intro V hv hlt
  obtain ⟨I,hi,hp⟩ := hf V hv hlt
  obtain ⟨y,hy,he⟩ := h _ (block_degree hD _ _ (ambient_dim V)) hi
  refine ⟨y,hy, le_trans ?_ (minor_le _ I)⟩
  rw [weighted_minor,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    T ≤ T * (K * |Pev (block A (chosen V) I) y|) := le_mul_of_one_le_right hT.le he
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                  (ht _ (ambient_dim V) I hp) (abs_nonneg _)

end
end BLSpectrum
