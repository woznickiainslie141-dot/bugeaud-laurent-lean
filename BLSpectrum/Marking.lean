module
public import BLSpectrum.Statement
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
open Filter Set Topology MeasureTheory
open scoped ENNReal
namespace BLSpectrum

/-- Finite descent stops as soon as length is below the Lebesgue number. -/
theorem dyadic_first {P : ℝ → ℝ → Prop} {K : Set ℝ} {δ C : ℝ}
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hsmall : ∀ a b, a < b → P a b → b-a < δ → Icc a b ∩ K = ∅)
    (hchild : ∀ a b, a < b → P a b → ∀ c d, a ≤ c → c < d → d ≤ b →
      2*(d-c) = b-a → ¬ P c d → volume.real (Icc c d ∩ K) ≤ C*(d-c))
    {a b : ℝ} (hab : a < b) (hp : P a b) :
    volume.real (Icc a b ∩ K) ≤ C * (b-a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ)<2)
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,div_lt_one hd] at hn
    rw [hsmall a b hab hp hn]
    simpa using mul_nonneg hc (sub_nonneg.mpr hab.le)
  | succ n ih =>
    rw [div_lt_iff₀ hd, pow_succ] at hn
    have step (c d : ℝ) (ha : a ≤ c) (hcd : c < d) (hb : d ≤ b) (he : 2*(d-c) = b-a) :
        volume.real (Icc c d ∩ K) ≤ C * (d-c) := by
      by_cases h : P c d
      · exact ih hcd h ((div_lt_iff₀ hd).mpr (by linarith))
      · exact hchild a b hab hp c d ha hcd hb he h
    let m := (a+b)/2
    have hm : a < m := by unfold m; linarith
    have hm' : m < b := by unfold m; linarith
    have he : Icc a b ∩ K = Icc a m ∩ K ∪ Icc m b ∩ K := by
      rw [← union_inter_distrib_right,Icc_union_Icc_eq_Icc hm.le hm'.le]
    rw [he]
    refine (measureReal_union_le _ _).trans ?_
    have h₁ := step a m le_rfl hm hm'.le (by unfold m; ring)
    have h₂ := step m b hm.le hm' le_rfl (by unfold m; ring)
    linarith

variable {α : Type*} [PartialOrder α]

def comparable (s t : α) : Prop := s ≤ t ∨ t ≤ s

def ChainIn (A : Set α) (c : Finset α) : Prop :=
  (∀ s ∈ c, s ∈ A) ∧ ∀ s ∈ c, ∀ t ∈ c, comparable s t

def Marked (f : α → ℝ → ℝ) (u : ℝ) (A : Set α) (x : ℝ) : Prop :=
  ∃ c : Finset α, ChainIn A c ∧ (∀ s ∈ c, f s x ≤ 1) ∧
    ∀ t ∈ A, (∀ s ∈ c, comparable t s) → u ≤ f t x ∧ (t ∉ c → 1 ≤ f t x)

def Full (f : α → ℝ → ℝ) (A : Set α) (a b : ℝ) : Prop :=
  ∀ s ∈ A, ∃ x ∈ Icc a b, 1 ≤ f s x

def below (A : Set α) (s : α) : Set α := {t | t ∈ A ∧ t ≠ s ∧ comparable t s}

variable {A : Set α} {s : α} {f : α → ℝ → ℝ} {u x : ℝ}

theorem chain_insert [DecidableEq α] {c : Finset α} (hs : s ∈ A)
    (hc : ChainIn (below A s) c) : ChainIn A (insert s c) := by
  constructor
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hs
    · exact (hc.1 t ht).1
  · intro t ht r hr
    rcases Finset.mem_insert.mp ht with rfl | ht' <;> rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Or.inl le_rfl
    · exact Or.symm (hc.1 r hr').2.2
    · exact (hc.1 t ht').2.2
    · exact hc.2 t ht' r hr'

theorem mark_insert (hs : s ∈ A) (hl : u ≤ f s x) (hh : f s x ≤ 1)
    (hm : Marked f u (below A s) x) : Marked f u A x := by
  classical
  obtain ⟨c,hc,hup,hlo⟩ := hm
  refine ⟨insert s c, chain_insert hs hc, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hh
    · exact hup t ht
  · intro t ht hcom
    by_cases he : t = s
    · subst t
      exact ⟨hl,fun h => (h (Finset.mem_insert_self ..)).elim⟩
    obtain ⟨h₁,h₂⟩ := hlo t ⟨ht,he,hcom s (Finset.mem_insert_self ..)⟩
      (fun r hr => hcom r (Finset.mem_insert_of_mem hr))
    exact ⟨h₁,fun h => h₂ (fun hr => h (Finset.mem_insert_of_mem hr))⟩

theorem unmarked_small (hu : u ≤ 1) (h : ¬Marked f u A x) : ∃ s ∈ A, f s x < 1 := by
  by_contra! hn
  exact h ⟨∅, by simp [ChainIn], by simp, fun t ht _ =>
    ⟨hu.trans (hn t ht),fun _ => hn t ht⟩⟩

theorem tiny_full {K : Set ℝ} (hc : IsCompact K)
    (hu : u ≤ 1) (h : ∀ x ∈ K, ¬Marked f u A x) (hf : ∀ s, Continuous (f s)) :
    ∃ δ > 0, ∀ a b, a < b → Full f A a b → b-a < δ → Icc a b ∩ K = ∅ := by
  let V (s : A) := {x | f s.val x < 1}
  have ho (s : A) : IsOpen (V s) := isOpen_lt (hf s.val) continuous_const
  have hsub : K ⊆ ⋃ s, V s := by
    intro x hx
    obtain ⟨s,hs,hl⟩ := unmarked_small hu (h x hx)
    exact mem_iUnion.mpr ⟨⟨s,hs⟩,hl⟩
  obtain ⟨δ,hd,he⟩ := lebesgue_number_lemma_of_metric hc ho hsub
  refine ⟨δ,hd,?_⟩
  intro a b _ hp hl
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨hx,hx'⟩,hk⟩
  obtain ⟨s,hs⟩ := he x hk
  obtain ⟨y,⟨hy,hy'⟩,hge⟩ := hp s.val s.property
  apply hge.not_gt
  apply hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

def GoodAt (f : ℝ → ℝ) (u L : ℝ) : Prop :=
  ∀ a b, a < b → (∃ x ∈ Icc a b, 1 ≤ f x) →
    volume.real (Icc a b ∩ {x | f x < u}) ≤ L * (b-a)

theorem marking {L : ℝ} (hL : 0 ≤ L) (hu : u ≤ 1)
    (hf : ∀ s, Continuous (f s)) (hg : ∀ s, GoodAt (f s) u L)
    (m : ℕ) (hlen : ∀ c : Finset α, ChainIn A c → c.card ≤ m)
    {K : Set ℝ} (hc : IsCompact K) (h : ∀ x ∈ K, ¬Marked f u A x)
    {a b : ℝ} (hab : a < b) (hp : Full f A a b) :
    volume.real (Icc a b ∩ K) ≤ (4:ℝ)^m * L * (b-a) := by
  classical
  induction m generalizing A K a b with
  | zero =>
    have he : K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨s,hs,_⟩ := unmarked_small hu (h x hx)
      have hh := hlen {s} (by simp [ChainIn, hs, comparable])
      simp at hh
    rw [he,inter_empty]
    simpa using mul_nonneg hL (sub_nonneg.mpr hab.le)
  | succ m ih =>
    obtain ⟨δ,hd,hs⟩ := tiny_full hc hu h hf
    refine dyadic_first hd (by positivity) hs ?_ hab hp
    intro a b hab hp c d hac hcd hdb hlen' hn
    unfold Full at hn
    push Not at hn
    obtain ⟨s,hs,hsmall⟩ := hn
    have hsm : ∀ c' : Finset α, ChainIn (below A s) c' → c'.card ≤ m := by
      intro c' hcc
      have hns : s ∉ c' := fun he => (hcc.1 s he).2.1 rfl
      have hh := hlen _ (chain_insert hs hcc)
      rwa [Finset.card_insert_of_notMem hns, Nat.succ_le_succ_iff] at hh
    let K' := (K ∩ Icc c d) ∩ {x | u ≤ f s x}
    have hc' : IsCompact K' :=
      (hc.inter_right isClosed_Icc).inter_right (isClosed_le continuous_const (hf s))
    have hnot (x : ℝ) (hx : x ∈ K') : ¬ Marked f u (below A s) x :=
      fun e => h x hx.1.1 (mark_insert hs hx.2 (hsmall x hx.1.2).le e)
    have hr := ih hsm hc' hnot hab (fun r hr => hp r hr.1)
    have hl := hg s a b hab (hp s hs)
    have hsub : Icc c d ∩ K ⊆ (Icc a b ∩ {x | f s x < u}) ∪ (Icc a b ∩ K') := by
      rintro x ⟨hx,hk⟩
      have hx' : x ∈ Icc a b := Icc_subset_Icc hac hdb hx
      rcases lt_or_ge (f s x) u with e|e
      · exact Or.inl ⟨hx',e⟩
      · exact Or.inr ⟨hx',⟨hk,hx⟩,e⟩
    have hfin : volume ((Icc a b ∩ {x | f s x < u}) ∪ (Icc a b ∩ K')) ≠ ∞ :=
      measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left) measure_Icc_lt_top.ne
    apply (measureReal_mono hsub hfin).trans
    apply (measureReal_union_le _ _).trans
    have ht : L*(b-a) ≤ (4:ℝ)^m * L * (b-a) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hL (sub_nonneg.mpr hab.le))
        (one_le_pow₀ (by norm_num))
    apply (add_le_add (hl.trans ht) hr).trans
    rw [pow_succ,← hlen']
    exact le_of_eq (by ring)

end BLSpectrum
