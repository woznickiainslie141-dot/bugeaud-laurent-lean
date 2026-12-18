module
public import BLSpectrum.Reduction
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
@[expose] public section
open Filter Set Topology
namespace BLSpectrum

/-- Baire on the closure permits only the approximants to belong to S. -/
theorem meet_on_closure {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] {S : Set X} (hs : S.Nonempty)
    {U : ℕ → Set X} (ho : ∀ j, IsOpen (U j))
    (hd : ∀ j, S ⊆ closure (S ∩ U j)) :
    ∃ x ∈ closure S, ∀ j, x ∈ U j := by
  let T := closure S
  have ht : IsClosed T := isClosed_closure
  let _ : TopologicalSpace.IsCompletelyMetrizableSpace T := ht.isCompletelyMetrizableSpace
  have : Nonempty T := hs.closure.to_subtype
  let V (j : ℕ) : Set T := Subtype.val ⁻¹' U j
  have hv (j : ℕ) : Dense (V j) := by
    apply dense_iff_inter_open.mpr
    rintro W hw ⟨x,hx⟩
    obtain ⟨A,hA,rfl⟩ := isOpen_induced_iff.mp hw
    have hg : x.val ∈ closure (S ∩ U j) := closure_minimal (hd j) isClosed_closure x.property
    obtain ⟨y,hy,hy',hu⟩ := mem_closure_iff.mp hg A hA hx
    exact ⟨⟨y, subset_closure hy'⟩, hy, hu⟩
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen (f := V)
    (fun j => (ho j).preimage continuous_subtype_val) hv).nonempty
  exact ⟨x.val, x.property, fun j => mem_iInter.mp hx j⟩

abbrev LiftSpace := ℝ × (ℕ → ℕ)

def graphOfTails (G : Set ℝ) (B : ℕ → ℕ → Set ℝ) : Set LiftSpace :=
  {p | p.1 ∈ G ∧ ∀ i t, p.2 i ≤ t → p.1 ∉ B i t}

def ExtendTests (G : Set ℝ) (B : ℕ → ℕ → Set ℝ) (s : ℝ) : Prop :=
  ∀ x ∈ G, ∀ T : ℕ → ℕ, (∀ i t, T i ≤ t → x ∉ B i t) →
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ y ∈ G, |y-x| < ε ∧
      (∀ i ≤ n, ∀ t, T i ≤ t → y ∉ B i t) ∧
      ∃ q : ℕ, n ≤ q ∧ ∃ p : ℤ, |y - (p : ℝ) / q| < (q : ℝ) ^ (-s)

def hitOpen (s : ℝ) (j : ℕ) : Set ℝ :=
  {x | ∃ q : ℕ, j ≤ q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < (q : ℝ)^(-s)}

theorem isOpen_hitOpen (s : ℝ) (j : ℕ) : IsOpen (hitOpen s j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨q,hq,p,hp⟩
  exact mem_of_superset ((isOpen_lt
    (show Continuous (fun y : ℝ => |y - (p : ℝ)/q|) by fun_prop)
    (continuous_const (y := (q : ℝ)^(-s)))).mem_nhds hp) fun y hy => ⟨q,hq,p,hy⟩

variable {G : Set ℝ} {B : ℕ → ℕ → Set ℝ} {s : ℝ}

def Starts (G : Set ℝ) (B : ℕ → ℕ → Set ℝ) : Prop :=
  ∀ x ∈ G, ∀ i, ∀ᶠ t in atTop, x ∉ B i t

theorem Starts.exists_threshold (h : Starts G B) {x : ℝ} (hx : x ∈ G) :
    ∃ T : ℕ → ℕ, ∀ i t, T i ≤ t → x ∉ B i t := by
  choose T hT using fun i => eventually_atTop.mp (h x hx i)
  exact ⟨T,hT⟩

theorem graph_hits (hs : Starts G B) (he : ExtendTests G B s) (j : ℕ) :
    graphOfTails G B ⊆ closure (graphOfTails G B ∩ Prod.fst ⁻¹' hitOpen s j) := by
  rintro ⟨x,T⟩ ⟨hx,hT⟩
  choose y hy hdist hold hh using fun n : ℕ =>
    he x hx T hT (n+j) (1/((n : ℝ)+1)) (by positivity)
  choose R hR using fun n => hs.exists_threshold (hy n)
  let S (n i : ℕ) := if i ≤ n+j then T i else R n i
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => (y n, S n), fun n => ⟨⟨hy n,?_⟩,?_⟩, ?_⟩
  · intro i t
    change S n i ≤ t → y n ∉ B i t
    unfold S
    split
    · exact hold n i (by assumption) t
    · exact hR n i t
  · obtain ⟨q,hq,p,hp⟩ := hh n
    exact ⟨q,by omega,p,hp⟩
  · have hyt : Tendsto y atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
        with n hn
      rw [Real.dist_eq]
      exact (hdist n).trans hn
    apply hyt.prodMk_nhds
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    simp [S,show i ≤ n+j by omega]

theorem graph_limit {z : LiftSpace} (hz : z ∈ closure (graphOfTails G B))
    (i t : ℕ) (hi : z.2 i ≤ t) : z.1 ∉ interior (B i t) := by
  intro hin
  let W : Set LiftSpace := {p | p.2 i = z.2 i} ∩ Prod.fst ⁻¹' interior (B i t)
  have ho : IsOpen W :=
    ((isOpen_discrete ({z.2 i} : Set ℕ)).preimage
      (show Continuous (fun p : LiftSpace => p.2 i) by fun_prop)).inter
        (isOpen_interior.preimage continuous_fst)
  obtain ⟨p,⟨hp,hp'⟩,_,h⟩ := mem_closure_iff.mp hz W ho ⟨rfl,hin⟩
  exact h i t (le_trans (le_of_eq hp) hi) (interior_subset hp')

theorem graph_selection (hG : G.Nonempty)
    (hg : ∀ x ∈ G, Transcendental ℚ x ∧ x ∈ Ioo (0 : ℝ) 1)
    (hs : Starts G B) (he : ExtendTests G B s) :
    ∃ x : ℝ, Transcendental ℚ x ∧ x ∈ Ioo (0 : ℝ) 1 ∧ RationalHits x s ∧
      ∀ i, ∀ᶠ t in atTop, x ∉ interior (B i t) := by
  obtain ⟨f,hf⟩ := (Algebraic.countable ℚ ℝ).exists_eq_range ⟨0,isAlgebraic_zero⟩
  let U (j : ℕ) : Set LiftSpace :=
    Prod.fst ⁻¹' (hitOpen s j ∩ {f j}ᶜ)
  have ho (j : ℕ) : IsOpen (U j) :=
    ((isOpen_hitOpen s j).inter isClosed_singleton.isOpen_compl).preimage continuous_fst
  have hd (j : ℕ) : graphOfTails G B ⊆ closure (graphOfTails G B ∩ U j) := by
    refine (graph_hits hs he j).trans (closure_mono ?_)
    rintro p ⟨h₁,h₂⟩
    refine ⟨h₁,h₂,?_⟩
    intro heq
    apply (hg p.1 h₁.1).1
    change p.1 ∈ {x : ℝ | IsAlgebraic ℚ x}
    rw [hf]
    exact ⟨j, Eq.symm heq⟩
  obtain ⟨x,hx⟩ := hG
  obtain ⟨T,hT⟩ := hs.exists_threshold hx
  obtain ⟨z,hz,hu⟩ := meet_on_closure
    (show (graphOfTails G B).Nonempty from ⟨(x,T),hx,hT⟩) ho hd
  have ht : Transcendental ℚ z.1 := by
    intro h
    have hz' : z.1 ∈ range f := by rw [← hf]; exact h
    obtain ⟨j,hj⟩ := hz'
    exact (hu j).2 hj.symm
  have hi : z ∈ Prod.fst ⁻¹' Icc (0 : ℝ) 1 :=
    closure_minimal (s := graphOfTails G B) (t := Prod.fst ⁻¹' Icc (0:ℝ) 1)
      (fun p hp => Ioo_subset_Icc_self (hg p.1 hp.1).2)
      (isClosed_Icc.preimage continuous_fst) hz
  have h₀ : z.1 ≠ 0 := by rintro h; exact ht (h.symm ▸ isAlgebraic_zero)
  have h₁ : z.1 ≠ 1 := by rintro h; exact ht (h.symm ▸ isAlgebraic_one)
  refine ⟨z.1, ht, ⟨lt_of_le_of_ne hi.1 h₀.symm, lt_of_le_of_ne hi.2 h₁⟩, ?_, ?_⟩
  · apply frequently_atTop.mpr
    intro j
    obtain ⟨q,hq,p,hp⟩ := (hu j).1
    exact ⟨q,hq,p,hp.le⟩
  · exact fun i => eventually_atTop.mpr ⟨z.2 i, fun t h => graph_limit hz i t h⟩

end BLSpectrum
