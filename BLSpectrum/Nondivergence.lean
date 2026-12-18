module
public import BLSpectrum.Interpolation
public import BLSpectrum.Marking
public import BLSpectrum.Frames
public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section
open Matrix Set Module MeasureTheory Polynomial
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m : ℕ} {R : Type} [Fintype R] [Nonempty R]

theorem ambient_dim (V : VSpace m) : finrank ℝ V ≤ m := by
  simpa [Ambient] using V.finrank_le

theorem chain_card (c : Finset (VSpace m)) (hc : ChainIn {V | RationalSpace V} c) :
    c.card ≤ m+1 := by
  classical
  let r (V : VSpace m) := finrank ℝ V
  have hinj : Set.InjOn r (↑c) := by
    intro U hu V hv he
    by_contra hn
    rcases hc.2 U hu V hv with e | e
    · exact (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne e hn)).ne he
    · exact (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne e (Ne.symm hn))).ne he.symm
  have hs : c.image r ⊆ Finset.range (m+1) := by
    intro i hi
    obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (ambient_dim V))
  simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card hs

def planeSize (g : Matrix R (Fin m) ℝ) (V : VSpace m) := size (g * realMat (chosen V))

theorem marked_no_short {g : Matrix R (Fin m) ℝ} {u θ : ℝ}
    (ht : 0 ≤ θ) (hu : (m+1 : ℝ) * θ < u)
    {a : Fin m → ℤ} (ha : a ≠ 0) (hsmall : ∀ i, |(g *ᵥ vec a) i| ≤ θ)
    {c : Finset (VSpace m)} (hc : ChainIn {V | RationalSpace V} c)
    (hup : ∀ V ∈ c, planeSize g V ≤ 1)
    (hlo : ∀ W, RationalSpace W → (∀ V ∈ c, comparable W V) → u ≤ planeSize g W) :
    False := by
  classical
  have hv : vec a ≠ 0 := by
    intro e
    apply ha
    ext i
    have h := congrFun e i
    simpa [vec] using h
  let S := (insert (⊥ : VSpace m) c).filter (fun V => vec a ∉ V)
  have hn : S.Nonempty := ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,by simpa⟩⟩
  obtain ⟨V,hV,hmax⟩ := Finset.exists_max_image S (fun V => finrank ℝ V) hn
  obtain ⟨hVc,hnot⟩ := Finset.mem_filter.mp hV
  have hr : RationalSpace V ∧ planeSize g V ≤ 1 := by
    rcases Finset.mem_insert.mp hVc with h|h
    · subst V
      exact ⟨rational_bot _,(size_bot g).le⟩
    · exact ⟨hc.1 V h,hup V h⟩
  let W := Submodule.span ℝ {vec a} ⊔ V
  have hw (U : VSpace m) (hU : U ∈ c) : comparable W U := by
    have hcom : comparable V U := by
      rcases Finset.mem_insert.mp hVc with h|h
      · exact Or.inl (h ▸ bot_le)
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
  apply hu.not_ge
  have hd : (finrank ℝ V : ℝ) ≤ m := by exact_mod_cast ambient_dim V
  refine (hlo W ⟨_,_,hC⟩ hw).trans ((chosen_le g hC).trans ((extend_minor g _ _ hsmall).trans ?_))
  exact (mul_le_of_le_one_right (by positivity) hr.2).trans
    (mul_le_mul_of_nonneg_right (by linarith) ht)

def MinorsDegree (g : ℝ → Matrix R (Fin m) ℝ) (D : ℕ) : Prop :=
  ∀ (k : ℕ), k ≤ m → ∀ B : Frame m k, ∀ I : Fin k → R, ∃ P : ℝ[X],
    P.natDegree ≤ D ∧ ∀ y : ℝ, minor (g y * realMat B) I = P.eval y

def LargeMinors (g : ℝ → Matrix R (Fin m) ℝ) (a b : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ m → ∀ B : Frame m k, Free B →
    ∃ y ∈ Icc a b, 1 ≤ size (g y * realMat B)

theorem interval_nondivergence {g : ℝ → Matrix R (Fin m) ℝ} {D : ℕ}
    {a b θ u h : ℝ} (hab : a < b) (ht : 0 ≤ θ) (hu : (m+1 : ℝ) * θ < u)
    (hu' : u ≤ 1) (hh : 0 < h) (hD : (D+1 : ℝ) * u < h^D)
    (hpoly : MinorsDegree g D) (hlarge : LargeMinors g a b)
    {S : Set ℝ} (hs : MeasurableSet S) (hS : S ⊆ Icc a b)
    (hshort : ∀ x ∈ S, ∃ v : Fin m → ℤ, v ≠ 0 ∧ ∀ i, |(g x *ᵥ vec v) i| ≤ θ) :
    volume S ≤ ENNReal.ofReal ((4:ℝ)^(m+1) * (2*(D+1 : ℝ)*h)) * volume (Ioo a b) := by
  let f : VSpace m → ℝ → ℝ := fun V y => planeSize (g y) V
  have hcont (V : VSpace m) : Continuous (f V) := by
    let F (i : Fin (finrank ℝ V) → R) (y : ℝ) := |minor (g y * realMat (chosen V)) i|
    have he : f V = Finset.univ.sup' Finset.univ_nonempty F := by
      funext y
      rw [Finset.sup'_apply]
      rfl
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
    have h1 : 1 ≤ |P.eval x| := by rw [← hP,← hi]; exact hge
    refine polynomial_good hdeg hcd hx h1 ((by positivity : 0 ≤ (m+1 : ℝ)*θ).trans hu.le)
      hh hD inter_subset_left ?_
    rintro y ⟨_,hy⟩
    rw [← hP]
    exact (minor_le _ _).trans (le_of_lt hy)
  have hfull : Full f {V | RationalSpace V} a b := by
    intro V hV
    by_cases he : V = ⊥
    · subst V
      exact ⟨a,left_mem_Icc.mpr hab.le,(size_bot _).ge⟩
    exact hlarge _ (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp he)) (ambient_dim V)
      (chosen V) (chosen_rep hV).2
  have hfin : volume S ≠ ∞ := measure_ne_top_of_subset hS measure_Icc_lt_top.ne
  rw [hs.measure_eq_iSup_isCompact_of_ne_top hfin]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hcomp => ?_
  have hn (x : ℝ) (hx : x ∈ K) : ¬Marked f u {V | RationalSpace V} x := by
    rintro ⟨c,hc,hup,hlo⟩
    obtain ⟨v,hv,h₁⟩ := hshort x (hK hx)
    exact marked_no_short ht hu hv h₁ hc hup fun W hW e => (hlo W hW e).1
  have hbound := marking (by positivity) hu' hcont hgood (m+1) chain_card hcomp hn hab hfull
  rw [inter_eq_self_of_subset_right (hK.trans hS)] at hbound
  have he := ENNReal.ofReal_le_ofReal hbound
  rw [Measure.real,ENNReal.ofReal_toReal hcomp.measure_ne_top,
    ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioo] at he
  exact he

end
end BLSpectrum
