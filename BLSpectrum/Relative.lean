module
public import BLSpectrum.Rates


public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section
open Filter Matrix Set Module MeasureTheory Polynomial
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m : ℕ} {R : Type} [Fintype R] [Nonempty R]

theorem exclude_relative {g : Matrix R (Fin m) ℝ} {u θ : ℝ}
    (ht : 0 ≤ θ) (hu : (m+1 : ℝ) * θ < u)
    {L : VSpace m} {T : ℝ} (hT : 0 < T) (hl : RationalSpace L) (hbase : planeSize g L ≤ T)
    {a : Fin m → ℤ} (ha : vec a ∉ L) (hsmall : ∀ i, |(g *ᵥ vec a) i| ≤ θ)
    {c : Finset (VSpace m)} (hc : ChainIn {V | RationalSpace V ∧ L < V} c)
    (hup : ∀ V ∈ c, planeSize g V ≤ T)
    (hlo : ∀ W, RationalSpace W → L < W → (∀ V ∈ c, comparable W V) → u*T ≤ planeSize g W) :
    False := by
  classical
  let S := (insert L c).filter (fun V => vec a ∉ V)
  have hn : S.Nonempty := ⟨L,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ha⟩⟩
  obtain ⟨V,hV,hmax⟩ := Finset.exists_max_image S (fun V => finrank ℝ V) hn
  obtain ⟨hVc,hnot⟩ := Finset.mem_filter.mp hV
  have hr : RationalSpace V ∧ L ≤ V ∧ planeSize g V ≤ T := by
    rcases Finset.mem_insert.mp hVc with h|h
    · subst V
      exact ⟨hl,le_rfl,hbase⟩
    · exact ⟨(hc.1 V h).1,(hc.1 V h).2.le,hup V h⟩
  let W := Submodule.span ℝ {vec a} ⊔ V
  have hw (U : VSpace m) (hU : U ∈ c) : comparable W U := by
    have hcom : comparable V U := by
      rcases Finset.mem_insert.mp hVc with h|h
      · subst V; exact Or.inl (hc.1 U hU).2.le
      · exact hc.2 V h U hU
    by_cases e : U ≤ V
    · exact Or.inr (e.trans le_sup_right)
    have hlt := lt_of_le_not_ge (hcom.resolve_right e) e
    have haU : vec a ∈ U := by
      by_contra haU
      exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
        (hmax U (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hU, haU⟩))
    exact Or.inl (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr haU) hlt.le)
  have hB := chosen_rep hr.1
  have hC : Represents W (extend (chosen V) a) := by
    refine ⟨by rw [extend_space,hB.1],extend_free hB.2 ?_⟩
    rwa [hB.1]
  have hVW : L < W := by
    apply lt_of_le_not_ge (hr.2.1.trans le_sup_right)
    intro hle
    have haW : vec a ∈ W := Submodule.mem_sup_left (Submodule.subset_span (by simp))
    exact ha (hle haW)
  apply (mul_lt_mul_of_pos_right hu hT).not_ge
  have hd : (finrank ℝ V : ℝ) ≤ m := by exact_mod_cast ambient_dim V
  refine (hlo W ⟨_,_,hC⟩ hVW hw).trans ((chosen_le g hC).trans ((extend_minor g _ _ hsmall).trans ?_))
  exact (mul_le_mul_of_nonneg_left hr.2.2 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht) hT.le)

theorem relative_interval {g : ℝ → Matrix R (Fin m) ℝ} {D : ℕ}
    {a b θ u h : ℝ} (hab : a < b) (ht : 0 ≤ θ) (hu : (m+1 : ℝ) * θ < u)
    (hu' : u ≤ 1) (hh : 0 < h) (hD : (D+1 : ℝ) * u < h^D)
    (hpoly : MinorsDegree g D) {L : VSpace m} {T : ℝ}
    (hT : 0 < T) (hl : RationalSpace L)
    (hbase : ∀ y ∈ Icc a b, planeSize (g y) L ≤ T)
    (hlarge : ∀ V, RationalSpace V → L < V → ∃ y ∈ Icc a b, T ≤ planeSize (g y) V)
    {S : Set ℝ} (hs : MeasurableSet S) (hS : S ⊆ Icc a b)
    (hshort : ∀ x ∈ S, ∃ v : Fin m → ℤ, vec v ∉ L ∧ ∀ i, |(g x *ᵥ vec v) i| ≤ θ) :
    volume S ≤ ENNReal.ofReal ((4:ℝ)^(m+1) * (2*(D+1 : ℝ)*h)) * volume (Ioo a b) := by
  let f : VSpace m → ℝ → ℝ := fun V y => planeSize (g y) V / T
  have hcont (V : VSpace m) : Continuous (f V) := by
    let F (i : Fin (finrank ℝ V) → R) (y : ℝ) := |minor (g y * realMat (chosen V)) i|
    have he : (fun y => planeSize (g y) V) = Finset.univ.sup' Finset.univ_nonempty F := by
      funext y
      rw [Finset.sup'_apply]
      rfl
    apply Continuous.div_const
    rw [he]
    apply Continuous.finset_sup'
    intro i _
    obtain ⟨P,_,hP⟩ := hpoly _ (ambient_dim V) (chosen V) i
    simp only [F,hP]
    exact P.continuous.abs
  have hgood (V : VSpace m) : GoodAt (f V) u (2*(D+1 : ℝ)*h) := by
    rintro c d hcd ⟨x,hx,hge⟩
    obtain ⟨i,hi⟩ := size_attained (g x * realMat (chosen V))
    obtain ⟨P,hdeg,hP⟩ := hpoly _ (ambient_dim V) (chosen V) i
    have h1 : 1 ≤ |(C T⁻¹ * P).eval x| := by
      rw [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hT,inv_mul_eq_div,← hP,← hi]
      exact hge
    have hd : (C T⁻¹ * P).natDegree ≤ D :=
      natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hdeg)
    refine polynomial_good hd hcd hx h1 ((by positivity : 0 ≤ (m+1 : ℝ)*θ).trans hu.le)
      hh hD inter_subset_left ?_
    rintro y ⟨_,hy⟩
    rw [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hT,inv_mul_eq_div,← hP]
    exact (div_le_div_of_nonneg_right (minor_le _ _) hT.le).trans (le_of_lt hy)
  let A := {V | RationalSpace V ∧ L < V}
  have hfull : Full f A a b := by
    intro V hV
    obtain ⟨y,hy,hh⟩ := hlarge V hV.1 hV.2
    exact ⟨y,hy,(one_le_div hT).mpr hh⟩
  have hfin : volume S ≠ ∞ := measure_ne_top_of_subset hS measure_Icc_lt_top.ne
  rw [hs.measure_eq_iSup_isCompact_of_ne_top hfin]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hcomp => ?_
  have hn (x : ℝ) (hx : x ∈ K) : ¬Marked f u A x := by
    rintro ⟨c,hc,hup,hlo⟩
    obtain ⟨v,hv,h₁⟩ := hshort x (hK hx)
    refine exclude_relative ht hu hT hl (hbase x (hS (hK hx))) hv h₁ hc ?_ ?_
    · exact fun V hV => (div_le_one hT).mp (hup V hV)
    · exact fun W hW hw e => (le_div_iff₀ hT).mp (hlo W ⟨hW,hw⟩ e).1
  have hlen (c : Finset (VSpace m)) (hc : ChainIn A c) : c.card ≤ m+1 :=
    chain_card c ⟨fun V hV => (hc.1 V hV).1,hc.2⟩
  have hbound := marking (by positivity) hu' hcont hgood (m+1) hlen hcomp hn hab hfull
  rw [inter_eq_self_of_subset_right (hK.trans hS)] at hbound
  have he := ENNReal.ofReal_le_ofReal hbound
  rw [Measure.real,ENNReal.ofReal_toReal hcomp.measure_ne_top,
    ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioo] at he
  exact he

theorem summable_relative (m D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f : ℕ → ℝ≥0∞, (∑' t, f t) ≠ ∞ ∧
      ∀ᶠ t : ℕ in atTop, ∀ (R : Type) [Fintype R] [Nonempty R]
        (g : ℝ → Matrix R (Fin m) ℝ) (a b : ℝ) (S : Set ℝ),
        a < b → MinorsDegree g D → ∀ (L : VSpace m) (T : ℝ),
        0 < T → RationalSpace L → (∀ y ∈ Icc a b, planeSize (g y) L ≤ T) →
        (∀ V, RationalSpace V → L < V → ∃ y ∈ Icc a b, T ≤ planeSize (g y) V) →
        MeasurableSet S → S ⊆ Icc a b →
        (∀ x ∈ S, ∃ v : Fin m → ℤ, vec v ∉ L ∧ ∀ i, |(g x *ᵥ vec v) i| ≤ Real.exp (-c*t)) →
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
  intro R _ _ g l r S hl hpoly L T hT hlr hbase hbig hS hsub hsmall
  have hb : Real.exp (b*t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (h₂.le.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (by positivity)
  have hp : (D+1:ℝ) * Real.exp (b*t) < Real.exp (-α*t)^D := by
    rw [← Real.exp_nat_mul,show (D:ℝ)*(-α*t) = -α * D * t by ring]
    exact ht'
  exact relative_interval hl (Real.exp_pos _).le ht hb (Real.exp_pos _) hp
    hpoly hT hlr hbase hbig hS hsub hsmall
end
end BLSpectrum
