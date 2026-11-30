import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Nat.Log
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.CondVar
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Fixed-start functional central limit theorem for reversible Markov chains

Formal definitions and proofs for the accompanying manuscript
`fixed_start_kipnis_varadhan.tex`. Lean 4.36.0 and mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` were used to check this file.
The distribution on trajectories is the law of the canonical Markov chain.
The càdlàg target uses the Skorokhod J1 topology on the unit interval.

The final declarations are `fixedStartKipnisVaradhanInDistribution` for the
finite stationary variance limit and `barreraPeligradPeligradConjecture10` for
condition (14) of Barrera, C. Peligrad and M. Peligrad,
*Stochastic Processes and their Applications* 126 (2016), 1885–1900,
https://arxiv.org/abs/1503.05532. Both allow any measurable state space
equipped with the specified transition kernel. The scalar martingale array
CLT used for finite-dimensional projections carries its original Apache
license and attribution below.
-/

section PartMartingalePath
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators RealInnerProductSpace

namespace QuenchedKV.PathIdentification

abbrev Time := Icc (0 : ℝ) 1
abbrev Path := C(Time, ℝ)

/-- Simultaneously observe a continuous path at a finite set of times. -/
def sample (I : Finset Time) (p : Path) (i : I) : ℝ := p i.val

theorem continuous_sample (I : Finset Time) : Continuous (sample I) :=
  continuous_pi fun i ↦ continuous_eval_const i.val

private def coordinates (p : Path) (t : Time) : ℝ := p t

private lemma measurable_coordinates : Measurable coordinates :=
  measurable_pi_iff.mpr fun t ↦ ContinuousMap.measurable_eval t

private lemma comap_coordinates :
    (inferInstance : MeasurableSpace (Time → ℝ)).comap coordinates =
      (inferInstance : MeasurableSpace Path) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- Finite-dimensional laws determine a probability measure on the actual uniform
continuous-path space. The uncountable product used in the proof is equipped with
its product sigma-algebra. -/
theorem path_law_ext (p q : ProbabilityMeasure Path)
    (h : ∀ I : Finset Time, p.map (sample I) = q.map (sample I)) : p = q := by
  let F (I : Finset Time) : Measure (I → ℝ) := (p : Measure Path).map (sample I)
  have (I : Finset Time) : IsFiniteMeasure (F I) := by dsimp [F]; infer_instance
  have hP : IsProjectiveLimit ((p : Measure Path).map coordinates) F := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_coordinates]
    rfl
  have hQ : IsProjectiveLimit ((q : Measure Path).map coordinates) F := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_coordinates]
    exact congrArg ProbabilityMeasure.toMeasure (h I).symm
  have hprod := hP.unique hQ
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace (Time → ℝ)).comap coordinates] s :=
    comap_coordinates.ge s hs
  obtain ⟨t, ht, rfl⟩ := hs'
  simpa only [Measure.map_apply measurable_coordinates ht] using congrArg (· t) hprod

/-- Under tightness it suffices to establish convergence of the finite-dimensional
distributions. This also constructs the limiting continuous-path law from its
finite-dimensional laws, without postulating existence of a path law. -/
theorem exists_path_limit_of_tight_finite_dimensional
    (p : ℕ → ProbabilityMeasure Path) (q : (I : Finset Time) → ProbabilityMeasure (I → ℝ))
    (htight : IsTightMeasureSet {((m : ProbabilityMeasure Path) : Measure Path) |
      m ∈ Set.range p})
    (hfinite : ∀ I, Tendsto (fun n ↦ (p n).map (sample I)) atTop (𝓝 (q I))) :
    ∃ W : ProbabilityMeasure Path, (∀ I, W.map (sample I) = q I) ∧
      Tendsto p atTop (𝓝 W) := by
  have hc := isCompact_closure_of_isTightMeasureSet htight
  have hm : ∀ᶠ n in atTop, p n ∈ closure (Set.range p) :=
    .of_forall (fun n ↦ subset_closure (Set.mem_range_self n))
  obtain ⟨W, _, hW⟩ := hc.exists_mapClusterPt_of_frequently hm.frequently
  have identify (U : ProbabilityMeasure Path) (hu : MapClusterPt U atTop p)
      (I : Finset Time) : U.map (sample I) = q I := by
    have hu' := hu.continuousAt_comp (ProbabilityMeasure.continuous_map
      (continuous_sample I)).continuousAt
    by_contra hne
    have hd := (disjoint_nhds_nhds.mpr hne).mono_right (hfinite I)
    exact hu'.ne hd.eq_bot
  refine ⟨W, identify W hW, hc.tendsto_nhds_of_unique_mapClusterPt hm ?_⟩
  intro U _ hU
  exact path_law_ext U W (fun I ↦ (identify U hU I).trans (identify W hW I).symm)

/-- For path-valued random variables on a common source space, all finite-dimensional
convergence in the preceding theorem can be tested using one-dimensional projections.
In a martingale CLT these projections are weighted sums of the original differences. -/
theorem exists_path_limit_of_tight_scalar_projections
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (X : ℕ → Ω → Path)
    (hX : ∀ n, Measurable (X n))
    (q : (I : Finset Time) → ProbabilityMeasure (I → ℝ))
    (htight : IsTightMeasureSet {((m : ProbabilityMeasure Path) : Measure Path) |
      m ∈ Set.range (fun n ↦ P.map (X n))})
    (hproj : ∀ (I : Finset Time) (u : EuclideanSpace ℝ I),
      TendstoInDistribution
        (fun n ω ↦ ⟪WithLp.toLp 2 (sample I (X n ω)), u⟫) atTop
        (fun s : I → ℝ ↦ ⟪WithLp.toLp 2 s, u⟫)
        (fun _ ↦ (P : Measure Ω)) ((q I : ProbabilityMeasure (I → ℝ)) : Measure (I → ℝ))) :
    ∃ W : ProbabilityMeasure Path, (∀ I, W.map (sample I) = q I) ∧
      Tendsto (fun n ↦ P.map (X n)) atTop (𝓝 W) := by
  apply exists_path_limit_of_tight_finite_dimensional _ q htight
  intro I
  have hvec : TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 (sample I (X n ω))) atTop
      (fun s : I → ℝ ↦ WithLp.toLp 2 s) (fun _ ↦ (P : Measure Ω)) ((q I).toMeasure) :=
    (tendstoInDistribution_iff_tendstoInDistribution_inner
      (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).aemeasurable
      (fun n ↦ ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
        ((continuous_sample I).measurable.comp (hX n))).aemeasurable)).2 (hproj I)
  have hv := hvec.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : I ↦ ℝ)) |>.tendsto
  change Tendsto (fun n ↦ P.map (sample I ∘ X n)) atTop (𝓝 ((q I).map id)) at hv
  have hmap (n : ℕ) : (P.map (X n)).map (sample I) = P.map (sample I ∘ X n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P : Measure Ω).map (X n)).map (sample I) = _
    rw [Measure.map_map (continuous_sample I).measurable (hX n)]
    rfl
  have hid : (q I).map id = q I := by
    apply ProbabilityMeasure.toMeasure_injective
    change (q I : Measure (I → ℝ)).map id = _
    simp
  simpa only [hmap, hid] using hv

/-- A terminal overshoot bounds the probability of a martingale crossing a higher
barrier anywhere in a finite block. The functional tightness argument uses one such
bound per deterministic time block. -/
theorem martingale_block_overshoot {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F P) (r : ℝ≥0) (n : ℕ) :
    (r : ℝ≥0∞) * P {ω | ∃ k ≤ n, 2 * (r : ℝ) ≤ |M k ω|} ≤
      ENNReal.ofReal (∫ ω, max (|M n ω| - r) 0 ∂P) := by
  classical
  let H : ℕ → Ω → ℝ := fun k ω ↦ max (|M k ω| - r) 0
  have h_abs : Submartingale (fun k ω ↦ |M k ω|) F P := by
    have heq : (fun k ω ↦ |M k ω|) = (M ⊔ -M) := by
      funext k ω
      exact abs_eq_max_neg
    rw [heq]
    exact hM.submartingale.sup hM.neg.submartingale
  have hH : Submartingale H F P := (h_abs.sub_martingale (martingale_const F P (r : ℝ))).pos
  have hnon : 0 ≤ H := fun k ω ↦ le_max_right _ _
  let A := {ω | (r : ℝ) ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
                            (fun k ↦ H k ω)}
  have hsubset : {ω | ∃ k ≤ n, 2 * (r : ℝ) ≤ |M k ω|} ⊆ A := by
    rintro ω ⟨k, hk, hcross⟩
    exact (Finset.le_sup'_iff _).2
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
       le_trans (by linarith : (r : ℝ) ≤ |M k ω| - r) (le_max_left _ _)⟩
  calc
    _ ≤ (r : ℝ≥0∞) * P A := mul_le_mul_right (measure_mono hsubset) _
    _ ≤ ENNReal.ofReal (∫ ω in A, H n ω ∂P) := maximal_ineq hH hnon n
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral (hH.integrable n) (Filter.Eventually.of_forall (hnon n)))

/-- A family of path laws is tight if a common bound and a countable deterministic
modulus hold outside sets of uniformly small probability. -/
theorem path_laws_tight_of_moduli (p : ℕ → ProbabilityMeasure Path)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : ℝ, ∃ δ η : ℕ → ℝ,
      (∀ j, 0 < δ j) ∧ Tendsto η atTop (𝓝 0) ∧ ∀ n,
      (p n : Measure Path) {f | ∃ t, B < |f t|} +
        ∑' j, (p n : Measure Path) {f | ∃ s t, dist s t < δ j ∧ η j < dist (f s) (f t)}
          ≤ ε) :
    IsTightMeasureSet {((m : ProbabilityMeasure Path) : Measure Path) | m ∈ Set.range p} := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨B, δ, η, hδ, hη, htail⟩ := h ε hε
  let A : Set Path := {f | (∀ t, |f t| ≤ B) ∧
    ∀ j s t, dist s t < δ j → dist (f s) (f t) ≤ η j}
  let e := ContinuousMap.isometryEquivBoundedOfCompact Time ℝ
  let A' : Set (BoundedContinuousFunction Time ℝ) := e '' A
  have heq : UniformEquicontinuous ((↑) : A' → Time → ℝ) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro c hc
    obtain ⟨j, hj⟩ := (hη.eventually_lt_const hc).exists
    refine ⟨δ j, hδ j, fun s t hst f ↦ ?_⟩
    rcases f with ⟨g, f' , hf', rfl⟩
    exact lt_of_le_of_lt (hf'.2 j s t hst) hj
  have hcompact : IsCompact (closure A') :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A'
      (by rintro g t ⟨f, hf, rfl⟩; exact abs_le.mp (hf.1 t)) heq.equicontinuous
  refine ⟨e.symm '' closure A', hcompact.image e.symm.continuous, ?_⟩
  rintro μ ⟨m, ⟨n, rfl⟩, rfl⟩
  have hsub : A ⊆ e.symm '' closure A' := by
    intro f hf
    exact ⟨e f, subset_closure ⟨f, hf, rfl⟩, e.symm_apply_apply f⟩
  apply (measure_mono (compl_subset_compl.mpr hsub)).trans
  let U : Set Path := {f | ∃ t, B < |f t|}
  let V (j : ℕ) : Set Path := {f | ∃ s t, dist s t < δ j ∧ η j < dist (f s) (f t)}
  have hcov : Aᶜ ⊆ U ∪ ⋃ j, V j := by
    intro f hf
    by_contra hbad
    have hU : f ∉ U := fun hU ↦ hbad (Or.inl hU)
    have hV (j : ℕ) : f ∉ V j := fun hV ↦ hbad (Or.inr (Set.mem_iUnion.mpr ⟨j, hV⟩))
    exact hf ⟨fun t ↦ le_of_not_gt (fun ht ↦ hU ⟨t, ht⟩),
      fun j s t hst ↦ le_of_not_gt (fun hg ↦ hV j ⟨s, t, hst, hg⟩)⟩
  exact (measure_mono hcov).trans ((measure_union_le U (⋃ j, V j)).trans
    ((add_le_add_right (measure_iUnion_le V) _).trans (htail n)))

/-- The sum over the blocks of a regular grid of the limiting overshoots tends to
zero. Square integrability of the common limiting variable suffices. On a grid of
`m` blocks, apply this with scaling factor `b = √m`. -/
theorem scaled_terminal_excess_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {r : ℝ} (hr : 0 < r) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hlim : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ (b n) ^ 2 * ∫ ω, max (|Z ω| / b n - r) 0 ∂P) atTop (𝓝 0) := by
  let H (n : ℕ) (ω : Ω) : ℝ := (b n) ^ 2 * max (|Z ω| / b n - r) 0
  have Hmeas (n : ℕ) : AEStronglyMeasurable (H n) P := by
    have hc : Continuous (fun z : ℝ ↦ (b n)^2 * max (|z| / b n - r) 0) := by fun_prop
    exact hc.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  have Hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖H n ω‖ ≤ (Z ω) ^ 2 / r := by
    apply Filter.Eventually.of_forall
    intro ω
    have hbn := hb n
    have hpos : 0 ≤ H n ω := mul_nonneg (sq_nonneg _) (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    by_cases h : |Z ω| / b n ≤ r
    · simp only [H, max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact div_nonneg (sq_nonneg _) hr.le
    · have hcross : r * b n ≤ |Z ω| := ((lt_div_iff₀ hbn).mp (lt_of_not_ge h)).le
      dsimp only [H]
      rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)), le_div_iff₀ hr]
      have hcollapse : (b n) ^ 2 * (|Z ω| / b n - r) = b n * |Z ω| - b n ^ 2 * r := by
        field_simp
      rw [hcollapse, ← sq_abs (Z ω)]
      nlinarith [mul_le_mul_of_nonneg_right hcross (abs_nonneg (Z ω)),
        sq_nonneg (b n * r)]
  have Hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ H n ω) atTop (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro ω
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (eventually_ge_atTop (|Z ω| / r))] with n hn
    have h : |Z ω| / b n ≤ r := (div_le_iff₀ (hb n)).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ hr).mp hn)
    simp only [H, max_eq_right (sub_nonpos.mpr h), mul_zero]
  have hconv := tendsto_integral_of_dominated_convergence (fun ω ↦ (Z ω)^2 / r) Hmeas
    (hZ.integrable_sq.div_const r) Hbound Hlim
  simpa only [H, integral_const_mul, integral_zero] using hconv

/-- The overshoot inequality for the increment from a deterministic block boundary. -/
theorem martingale_segment_overshoot {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F P) (r : ℝ≥0) (a n : ℕ) :
    (r : ℝ≥0∞) * P {ω | ∃ k ≤ n, 2 * (r : ℝ) ≤ |M (a+k) ω - M a ω|} ≤
      ENNReal.ofReal (∫ ω, max (|M (a+n) ω - M a ω| - r) 0 ∂P) := by
  let G : Filtration ℕ mΩ := ⟨fun k ↦ F (a+k),
    fun _ _ h ↦ F.mono (Nat.add_le_add_left h a), fun k ↦ F.le (a+k)⟩
  have hshift : Martingale (fun k ↦ M (a+k)) G P :=
    ⟨fun k ↦ hM.1 (a+k), fun i j h ↦ hM.2 (a+i) (a+j) (Nat.add_le_add_left h a)⟩
  have hadapt (i : ℕ) : StronglyMeasurable[G i] (M a) :=
    (hM.1 a).mono (F.mono (Nat.le_add_right a i))
  have hfixed : Martingale (fun _ ↦ M a) G P :=
    ⟨hadapt, fun i _ _ ↦ Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (G.le i) (hadapt i) (hM.integrable a))⟩
  exact martingale_block_overshoot (hshift.sub hfixed) r n

private def excess (r z : ℝ) : ℝ := max (|z| - r) 0

private theorem excess_mem_Icc {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    excess r z ∈ Icc 0 |z| :=
  ⟨le_max_right _ _, max_le (sub_le_self _ hr) (abs_nonneg _)⟩

private theorem integral_excess_clip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    (∫ ω, excess r (X ω) ∂P) - (∫ ω, min (excess r (X ω)) K ∂P) ∈
      Icc 0 ((∫ ω, (X ω)^2 ∂P) / K) := by
  have hc : Continuous (excess r) := by unfold excess; fun_prop
  have hi : Integrable (fun ω ↦ excess r (X ω)) P := by
    apply (hX.integrable (by norm_num)).abs.mono' (hc.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro ω
    have h := excess_mem_Icc hr (X ω)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hclip : Integrable (fun ω ↦ min (excess r (X ω)) K) P := by
    have hc' : Continuous (fun z ↦ min (excess r z) K) := hc.min continuous_const
    apply (integrable_const K).mono' (hc'.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro ω
    have hnn : 0 ≤ min (excess r (X ω)) K := le_min (excess_mem_Icc hr _).1 hK.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using min_le_right (excess r (X ω)) K
  refine ⟨sub_nonneg.mpr (integral_mono hclip hi (fun _ ↦ min_le_left _ _)), ?_⟩
  rw [← integral_sub hi hclip, ← integral_div]
  apply integral_mono (hi.sub hclip) (hX.integrable_sq.div_const K)
  intro ω
  change excess r (X ω) - min (excess r (X ω)) K ≤ (X ω)^2 / K
  have hat := excess_mem_Icc hr (X ω)
  by_cases h : excess r (X ω) ≤ K
  · simp only [min_eq_left h, sub_self]
    exact div_nonneg (sq_nonneg _) hK.le
  · rw [min_eq_right (le_of_not_ge h), le_div_iff₀ hK, ← sq_abs (X ω)]
    have hle : K ≤ |X ω| := (le_of_not_ge h).trans hat.2
    nlinarith [mul_le_mul_of_nonneg_right hat.2 hK.le,
      mul_le_mul_of_nonneg_right hle (abs_nonneg (X ω)), sq_nonneg K]

/-- Weak convergence of terminal increments together with a uniform second-moment
bound gives convergence of the unbounded overshoot expectations in Doob's bound. -/
theorem integral_terminal_excess_of_weak_convergence
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hweak : TendstoInDistribution X atTop Z (fun _ ↦ P) Q)
    (hX : ∀ n, MemLp (X n) 2 P) (hZ : MemLp Z 2 Q)
    {C : ℝ} (hC : ∀ n, ∫ ω, (X n ω)^2 ∂P ≤ C) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n ↦ ∫ ω, max (|X n ω| - r) 0 ∂P) atTop
      (𝓝 (∫ ω, max (|Z ω| - r) 0 ∂Q)) := by
  let V := max C (∫ ω, (Z ω)^2 ∂Q)
  have hV : 0 ≤ V := le_trans (integral_nonneg (fun _ ↦ sq_nonneg _)) (le_max_right _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := 4 * (V + 1) / ε
  have hK : 0 < K := by dsimp [K]; positivity
  have htail : V / K < ε / 4 := by
    rw [div_lt_iff₀ hK]
    dsimp only [K]
    field_simp
    linarith
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ min (excess r z) K) (by unfold excess; fun_prop) K
    (fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg
      (le_min (excess_mem_Icc hr z).1 hK.le)]; exact min_le_right _ _)
  have hclip := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hweak.forall_aemeasurable hweak.aemeasurable_limit).mp hweak f
  filter_upwards [(Metric.tendsto_nhds.mp hclip) (ε/2) (half_pos hε)] with n hn
  change dist (∫ ω, min (excess r (X n ω)) K ∂P) (∫ ω, min (excess r (Z ω)) K ∂Q) < _ at hn
  change dist (∫ ω, excess r (X n ω) ∂P) (∫ ω, excess r (Z ω) ∂Q) < ε
  rw [Real.dist_eq, abs_lt] at hn ⊢
  have hxn := integral_excess_clip (hX n) hr hK
  have hzn := integral_excess_clip hZ hr hK
  have hx := (div_le_div_of_nonneg_right ((hC n).trans (le_max_left _ _)) hK.le).trans_lt htail
  have hz := (div_le_div_of_nonneg_right (le_max_right C _) hK.le).trans_lt htail
  constructor <;> linarith [hn.1, hn.2, hxn.1, hxn.2, hzn.1, hzn.2]

/-- Paths whose oscillation exceeds `η` on some interval shorter than `δ`. -/
def largeOscillation (η δ : ℝ) : Set Path :=
  {f | ∃ s t, dist s t < δ ∧ η < dist (f s) (f t)}

private noncomputable def mesh (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem mesh_antitone : Antitone mesh := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hij 1

private theorem mesh_tends : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem largeOscillation_mono (η : ℝ) : Monotone (largeOscillation η) := by
  rintro _ _ h f ⟨s, t, hst, hlarge⟩
  exact ⟨s, t, hst.trans_le h, hlarge⟩

private theorem open_largeOscillation (η δ : ℝ) : IsOpen (largeOscillation η δ) := by
  have heq : largeOscillation η δ =
      ⋃ s : Time, ⋃ t : Time, ⋃ (_ : dist s t < δ), {f : Path | η < dist (f s) (f t)} := by
    ext f
    simp only [largeOscillation, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact isOpen_iUnion fun s ↦ isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦
    isOpen_lt continuous_const ((continuous_eval_const s).dist (continuous_eval_const t))

private theorem uniformly_small_measure_of_eventually
    {A : ℕ → Set Path} (hmeas : ∀ j, MeasurableSet (A j)) (hmono : Antitone A)
    (hempty : ⋂ j, A j = ∅) (p : ℕ → ProbabilityMeasure Path) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hevent : ∃ j, ∀ᶠ n in atTop, (p n : Measure Path) (A j) ≤ ε) :
    ∃ j, ∀ n, (p n : Measure Path) (A j) ≤ ε := by
  have hfirst (n : ℕ) : ∃ j, (p n : Measure Path) (A j) ≤ ε := by
    have h := tendsto_measure_iInter_atTop (μ := (p n : Measure Path))
      (fun j ↦ (hmeas j).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at h
    obtain ⟨j, hj⟩ := (h.eventually_lt_const hε).exists
    exact ⟨j, hj.le⟩
  have hfin (N : ℕ) : ∃ j, ∀ n < N, (p n : Measure Path) (A j) ≤ ε := by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hk⟩ := hfirst N
      refine ⟨max j k, fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact (measure_mono (hmono (le_max_left j k))).trans (hj n hn)
      · exact (measure_mono (hmono (le_max_right j k))).trans hk
  obtain ⟨j, hj⟩ := hevent
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hj
  obtain ⟨k, hk⟩ := hfin N
  refine ⟨max j k, fun n ↦ ?_⟩
  rcases le_or_gt N n with h | h
  · exact (measure_mono (hmono (le_max_left j k))).trans (hN n h)
  · exact (measure_mono (hmono (le_max_right j k))).trans (hk n h)

/-- Asymptotic bounds on the uniform norm and the modulus of continuity of path
laws imply tightness of the *whole* sequence. The two input bounds may each discard
a finite initial segment that depends on the chosen tolerance and mesh. -/
theorem path_laws_tight_of_asymptotic_moduli (p : ℕ → ProbabilityMeasure Path)
    (hrange : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : ℕ, ∀ᶠ n in atTop,
      (p n : Measure Path) {f | ∃ t, (B : ℝ) < |f t|} ≤ ε)
    (hosc : ∀ η : ℝ, 0 < η → ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, (p n : Measure Path) (largeOscillation η δ) ≤ ε) :
    IsTightMeasureSet {((m : ProbabilityMeasure Path) : Measure Path) | m ∈ Set.range p} := by
  classical
  apply path_laws_tight_of_moduli
  intro ε hε
  have hhalf := ENNReal.half_pos hε.ne'
  let A (B : ℕ) : Set Path := {f | ∃ t, (B : ℝ) < |f t|}
  have hAopen (B : ℕ) : IsOpen (A B) := by
    have h : A B = ⋃ t : Time, {f : Path | (B : ℝ) < |f t|} := by ext f; simp [A]
    rw [h]
    exact isOpen_iUnion fun t ↦ isOpen_lt continuous_const (continuous_eval_const t).abs
  have hAanti : Antitone A := by
    rintro i j hij f ⟨t, ht⟩
    exact ⟨t, ht.trans_le' (Nat.cast_le.mpr hij)⟩
  have hAemp : ⋂ j, A j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨N, hN⟩ := exists_nat_gt ‖f‖
    obtain ⟨t, ht⟩ := Set.mem_iInter.mp hf N
    exact (show |f t| ≤ ‖f‖ from f.norm_coe_le_norm t).not_gt (hN.trans ht)
  obtain ⟨B, hB⟩ := uniformly_small_measure_of_eventually (fun j ↦ (hAopen j).measurableSet)
    hAanti hAemp p hhalf (hrange _ hhalf)
  obtain ⟨u, hu, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
  have hmod (k : ℕ) : ∃ j, ∀ n, (p n : Measure Path) (largeOscillation (mesh k) (mesh j)) ≤ u k := by
    have hk : 0 < mesh k := by dsimp [mesh]; positivity
    have hanti := (largeOscillation_mono (mesh k)).comp_antitone mesh_antitone
    have hemp : (⋂ j, largeOscillation (mesh k) (mesh j)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have huc := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous f.continuous) (mesh k) hk
      obtain ⟨δ, hδ, hmod⟩ := huc
      obtain ⟨j, hj⟩ := (mesh_tends.eventually_lt_const hδ).exists
      obtain ⟨s, t, hst, hg⟩ := Set.mem_iInter.mp hf j
      exact (hmod (hst.trans hj)).not_gt hg
    apply uniformly_small_measure_of_eventually
      (fun j ↦ (open_largeOscillation (mesh k) (mesh j)).measurableSet) hanti hemp p (hu k)
    obtain ⟨δ, hδ, hδtail⟩ := hosc (mesh k) hk (u k) (hu k)
    obtain ⟨j, hj⟩ := (mesh_tends.eventually_lt_const hδ).exists
    exact ⟨j, hδtail.mono fun n hn ↦ (measure_mono ((largeOscillation_mono _) hj.le)).trans hn⟩
  choose j hj using hmod
  refine ⟨B, fun k ↦ mesh (j k), mesh, fun k ↦ ?_, mesh_tends, fun n ↦ ?_⟩
  · dsimp [mesh]; positivity
  · exact (add_le_add (hB n) ((tsum_le_tsum (fun k ↦ hj k n)).trans hsum.le)).trans_eq
      (ENNReal.add_halves ε)

/-- Coefficient of a single difference in a linear combination of prefix sums. -/
noncomputable def prefixWeight {ι : Type*} [Fintype ι] (u : ι → ℝ) (L : ι → ℕ)
    (i : ℕ) : ℝ := ∑ j, if i < L j then u j else 0

private theorem sum_prefix_indicator (f : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n) :
    ∑ i ∈ Finset.range n, (if i < m then f i else 0) = ∑ i ∈ Finset.range m, f i := by
  have hfin : (Finset.range n).filter (fun i ↦ i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfin]

/-- A weighted prefix sum is exactly the corresponding linear combination of prefix sums. -/
theorem sum_prefixWeight {ι : Type*} [Fintype ι] (u : ι → ℝ) (L : ι → ℕ)
    (n : ℕ) (hL : ∀ j, L j ≤ n) (v : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, prefixWeight u L i * v i =
      ∑ j, u j * ∑ i ∈ Finset.range (L j), v i := by
  classical
  simp only [prefixWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, ← sum_prefix_indicator (fun i ↦ u j * v i) (hL j)]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Quadratic variation of a finite-dimensional probe expands into a deterministic
linear combination of the unweighted clocks at the pairwise minimum prefix times. -/
theorem sum_prefixWeight_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) (L : ι → ℕ)
    (n : ℕ) (hL : ∀ j, L j ≤ n) (v : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (prefixWeight u L i)^2 * v i =
      ∑ j, ∑ k, u j * u k * ∑ i ∈ Finset.range (min (L j) (L k)), v i := by
  classical
  simp only [prefixWeight, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← sum_prefix_indicator (fun i ↦ u j * u k * v i) ((min_le_left _ _).trans (hL j))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lt_min_iff]
  split_ifs <;> simp_all [mul_comm]

theorem abs_prefixWeight_le {ι : Type*} [Fintype ι] (u : ι → ℝ) (L : ι → ℕ) (i : ℕ) :
    |prefixWeight u L i| ≤ ∑ j, |u j| := by
  unfold prefixWeight
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp

/-- The integer observation time for the step process at scale `n`. -/
noncomputable def observation (n : ℕ) (t : Time) : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊

theorem observation_le (n : ℕ) (t : Time) : observation n t ≤ n := by
  have h : (n : ℝ) * t ≤ n := by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  simpa only [observation, Nat.floor_natCast] using Nat.floor_mono h

theorem observation_min (n : ℕ) (s t : Time) :
    observation n (min s t) = min (observation n s) (observation n t) := by
  have hm : Monotone (observation n) := fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  exact hm.map_min

/-- A convergent clock average gives the clock at every fixed time, including zero. -/
theorem observation_clock {v : ℕ → ℝ} {a : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, v i) / n) atTop (𝓝 a)) (t : Time) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (observation n t), v i) / n)
      atTop (𝓝 (a * (t : ℝ))) := by
  rcases t.property.1.eq_or_lt with ht | ht
  · simp [observation, ← ht]
  have hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have hn : Tendsto (fun n ↦ observation n t) atTop atTop := tendsto_nat_floor_atTop.comp hg
  have hr := tendsto_nat_floor_div_atTop.comp hg
  have hf := (hv.comp hn).mul (hr.mul_const (t : ℝ))
  rw [one_mul] at hf
  apply hf.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0:ℕ)] with n hobs hn'
  change ((∑ i ∈ Finset.range (observation n t), v i) / (observation n t : ℕ)) *
    (((observation n t : ℕ) : ℝ) / ((n : ℝ) * t) * t) = _
  have h1 : (0:ℝ) < observation n t := by exact_mod_cast hobs
  have h2 : (0:ℝ) < n := by exact_mod_cast hn'
  field_simp

/-- Deterministic triangular-array weights of a finite-dimensional projection. -/
noncomputable def observationWeight {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ι → Time)
    (n i : ℕ) : ℝ := prefixWeight u (fun j ↦ observation n (t j)) i / Real.sqrt n

theorem observationWeight_bound {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ι → Time)
    (n i : ℕ) : |observationWeight u t n i| ≤ (∑ j, |u j|) / Real.sqrt n := by
  rw [observationWeight, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_prefixWeight_le ..) (Real.sqrt_nonneg _)

theorem observationWeight_rowSum {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ι → Time)
    (n : ℕ) (d : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, observationWeight u t n i * d i =
      ∑ j, u j * ((∑ i ∈ Finset.range (observation n (t j)), d i) / Real.sqrt n) := by
  classical
  unfold observationWeight
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_prefixWeight _ _ _ (fun j ↦ observation_le n (t j))]
  simp only [mul_div_assoc, Finset.sum_div]

/-- The Cramér–Wold bracket for any observation vector has its precise Brownian
limit, as soon as the original deterministic sequence of clock averages converges. -/
theorem observationWeight_clock_limit {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ι → Time)
    {v : ℕ → ℝ} {a : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, v i) / n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (observationWeight u t n i)^2 * v i)
      atTop (𝓝 (∑ j, ∑ k, u j * u k * (a * (min (t j) (t k) : Time)))) := by
  classical
  have hconv (j k : ι) := (observation_clock hv (min (t j) (t k))).const_mul (u j * u k)
  have hs := tendsto_finsetSum Finset.univ (fun j _ ↦
    tendsto_finsetSum Finset.univ (fun k _ ↦ hconv j k))
  apply hs.congr
  intro n
  unfold observationWeight
  simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_prefixWeight_sq _ _ _ (fun j ↦ observation_le n (t j))]
  simp_rw [Finset.sum_div, ← observation_min, mul_div_assoc]
  simp only [Finset.sum_div]

/-- The `j`-th endpoint of a regular partition into `m+1` intervals, clipped at 1. -/
noncomputable def grid (m j : ℕ) : Time :=
  ⟨min ((j : ℝ) / ((m : ℝ)+1)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

theorem grid_mono (m : ℕ) : Monotone (grid m) := by
  intro j k hjk
  change min ((j:ℝ)/((m:ℝ)+1)) 1 ≤ min ((k:ℝ)/((m:ℝ)+1)) 1
  exact min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (by positivity))

theorem grid_width (m : ℕ) (j : Fin (m+1)) :
    (grid m (j+2) : ℝ) - (grid m j : ℝ) ≤ 2 / ((m : ℝ)+1) := by
  have hp : 0 < (m : ℝ)+1 := by positivity
  have hj : (j : ℝ) / ((m : ℝ)+1) ≤ 1 := (div_le_iff₀ hp).mpr (by
    rw [one_mul]; exact_mod_cast j.isLt.le)
  change min _ 1 - min _ 1 ≤ _
  rw [min_eq_left hj]
  apply (sub_le_sub_right (min_le_left _ _) _).trans
  push_cast
  ring_nf
  exact le_rfl

/-- Two times less than one mesh apart lie in a common doubled grid interval. -/
theorem grid_cover (m : ℕ) {s t : Time} (hst : s ≤ t) (hclose : dist s t < mesh m) :
    ∃ j : Fin (m+1), grid m j ≤ s ∧ t ≤ grid m ((j : ℕ)+2) := by
  let q : ℝ := (m : ℝ)+1
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : (t : ℝ) - (s : ℝ) < 1 / q := by
    change |(s : ℝ) - (t : ℝ)| < 1 / q at hclose
    rwa [abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ (t:ℝ) from hst)), neg_sub] at hclose
  rcases lt_or_eq_of_le s.property.2 with hs | hs
  · let k : ℕ := ⌊q * (s : ℝ)⌋₊
    have hn : 0 ≤ q * (s : ℝ) := mul_nonneg hq.le s.property.1
    have hk : k < m+1 := (Nat.floor_lt hn).mpr (by
      rw [Nat.cast_add, Nat.cast_one]; exact (mul_lt_mul_of_pos_left hs hq).trans_eq (mul_one _))
    have hlo : (k : ℝ) ≤ q*(s : ℝ) := Nat.floor_le hn
    have hhi : q*(s : ℝ) < (k : ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨⟨k, hk⟩, (min_le_left _ _).trans ((div_le_iff₀ hq).mpr (by linarith)), ?_⟩
    change (t : ℝ) ≤ min (((k+2 : ℕ) : ℝ) / q) 1
    refine le_min ((le_div_iff₀ hq).mpr ?_) t.property.2
    push_cast
    linarith [(lt_div_iff₀ hq).mp hc]
  · refine ⟨⟨m, Nat.lt_succ_self _⟩, ?_, ?_⟩
    · change min _ 1 ≤ (s : ℝ)
      rw [hs]
      exact min_le_right _ _
    · change (t : ℝ) ≤ min (((m+2 : ℕ) : ℝ) / q) 1
      refine le_min (t.property.2.trans ((le_div_iff₀ hq).mpr ?_)) t.property.2
      dsimp only [q]
      push_cast
      linarith

private theorem observation_mono (n : ℕ) : Monotone (observation n) :=
  fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

/-- If an interpolated path has a large oscillation, it differs substantially from
its step version somewhere, or the discrete process makes a large excursion inside
one of the doubled grid blocks. -/
theorem largeOscillation_grid {Ω : Type*} (X : Ω → Path) (M : ℕ → Ω → ℝ)
    (n m : ℕ) (r : ℝ) :
    X ⁻¹' largeOscillation (6*r) (mesh m) ⊆
      {ω | ∃ t, r < |X ω t - M (observation n t) ω|} ∪
      ⋃ j : Fin (m+1), {ω | ∃ k ≤ observation n (grid m ((j : ℕ)+2)) - observation n (grid m j),
        2*r ≤ |M (observation n (grid m j)+k) ω - M (observation n (grid m j)) ω|} := by
  intro ω hω
  by_contra hbad
  have happ (t : Time) : |X ω t - M (observation n t) ω| ≤ r :=
    le_of_not_gt (fun h ↦ hbad (Or.inl ⟨t, h⟩))
  have hblock (j : Fin (m+1)) {t : Time} (hlo : grid m j ≤ t)
      (hhi : t ≤ grid m ((j : ℕ)+2)) :
      |M (observation n t) ω - M (observation n (grid m j)) ω| < 2*r := by
    have ha := observation_mono n hlo
    have hb := observation_mono n hhi
    apply lt_of_not_ge
    intro hx
    apply hbad (Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩))
    refine ⟨observation n t - observation n (grid m j), Nat.sub_le_sub_right hb _, ?_⟩
    rwa [Nat.add_sub_of_le ha]
  obtain ⟨s, t, hst, hbig⟩ := hω
  wlog hle : s ≤ t generalizing s t
  · exact this t s (dist_comm t s ▸ hst) (dist_comm (X ω t) (X ω s) ▸ hbig) (le_of_not_ge hle)
  obtain ⟨j, hj1, hj2⟩ := grid_cover m hle hst
  have h1 := abs_le.mp (happ s)
  have h2 := abs_le.mp (happ t)
  have h3 := abs_lt.mp (hblock j hj1 (hle.trans hj2))
  have h4 := abs_lt.mp (hblock j (hj1.trans hle) hj2)
  rw [Real.dist_eq] at hbig
  exact hbig.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

def zeroTime : Time := ⟨0, le_rfl, zero_le_one⟩

private theorem bounded_of_small_oscillation (m : ℕ) (f : Path)
    (hf0 : f zeroTime = 0) {δ : ℝ} (hδ : mesh m < δ) (hf : f ∉ largeOscillation 1 δ) :
    ∀ t, |f t| ≤ (m : ℝ)+1 := by
  intro t
  let T (k : ℕ) : Time :=
    ⟨(grid m k : ℝ) * (t : ℝ), mul_nonneg (grid m k).property.1 t.property.1,
      (mul_le_mul_of_nonneg_right (grid m k).property.2 t.property.1).trans
        (by simpa only [one_mul] using t.property.2)⟩
  have ht (k : ℕ) (hk : k ≤ m+1) : (T k : ℝ) = ((k : ℝ)/((m:ℝ)+1)) * t := by
    change min _ 1 * _ = _
    have h : (k:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]; exact_mod_cast hk)
    rw [min_eq_left h]
  have hg (k : ℕ) (hk : k ≤ m+1) : |f (T k)| ≤ (k : ℝ) := by
    induction k with
    | zero =>
      have h : T 0 = zeroTime := Subtype.ext (by rw [ht _ (Nat.zero_le _)]; simp [zeroTime])
      simp [h, hf0]
    | succ k ih =>
      have hprev := ih (Nat.le_trans k.le_succ hk)
      have ha : dist (T (k+1)) (T k) < δ := by
        change |(T (k+1) : ℝ) - (T k : ℝ)| < δ
        rw [ht _ hk, ht _ (Nat.le_trans k.le_succ hk)]
        push_cast
        have h : ((k:ℝ)+1)/((m:ℝ)+1)*t-(k:ℝ)/((m:ℝ)+1)*t = t/((m:ℝ)+1) := by ring
        rw [h, abs_of_nonneg (div_nonneg t.property.1 (by positivity))]
        exact (div_le_div_of_nonneg_right t.property.2 (by positivity)).trans_lt hδ
      have hfd : dist (f (T (k+1))) (f (T k)) ≤ 1 :=
        le_of_not_gt fun h ↦ hf ⟨_, _, ha, h⟩
      rw [Real.dist_eq, abs_le] at hfd
      rw [abs_le] at hprev ⊢
      push_cast
      constructor <;> linarith [hfd.1, hfd.2, hprev.1, hprev.2]
  have hlast : T (m+1) = t := Subtype.ext (by
    rw [ht _ le_rfl]
    push_cast
    rw [div_self (by positivity), one_mul])
  simpa only [hlast, Nat.cast_add, Nat.cast_one] using hg (m+1) le_rfl

/-- For paths anchored at zero the modulus bound alone gives tightness. -/
theorem path_laws_tight_of_anchored_moduli (p : ℕ → ProbabilityMeasure Path)
    (hzero : ∀ n, (p n : Measure Path) {f | f zeroTime ≠ 0} = 0)
    (hosc : ∀ η : ℝ, 0 < η → ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, (p n : Measure Path) (largeOscillation η δ) ≤ ε) :
    IsTightMeasureSet {((m : ProbabilityMeasure Path) : Measure Path) | m ∈ Set.range p} := by
  apply path_laws_tight_of_asymptotic_moduli p _ hosc
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hosc 1 zero_lt_one ε hε
  obtain ⟨m, hm⟩ := (mesh_tends.eventually_lt_const hδ).exists
  refine ⟨m+1, hb.mono fun n hn ↦ ?_⟩
  have hsub : {f : Path | ∃ t, ((m+1 : ℕ):ℝ) < |f t|} ⊆
      {f | f zeroTime ≠ 0} ∪ largeOscillation 1 δ := by
    rintro f ⟨t, ht⟩
    by_contra h
    have hf0 : f zeroTime = 0 := by by_contra h'; exact h (Or.inl h')
    have hf : f ∉ largeOscillation 1 δ := fun h' ↦ h (Or.inr h')
    push_cast at ht
    exact ht.not_ge (bounded_of_small_oscillation m f hf0 hm hf t)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simpa only [hzero, zero_add] using hn))

private theorem excursion_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F P) {r : ℝ} (hr : 0 < r) (a b : ℕ) (hab : a ≤ b) :
    P.real {ω | ∃ k ≤ b-a, 2*r ≤ |M (a+k) ω - M a ω|} ≤
      (∫ ω, max (|M b ω - M a ω| - r) 0 ∂P) / r := by
  have h := martingale_segment_overshoot hM (⟨r, hr.le⟩ : ℝ≥0) a (b-a)
  rw [Nat.add_sub_of_le hab] at h
  let R : ℝ≥0 := ⟨r, hr.le⟩
  change (R : ℝ≥0∞) * P {ω | ∃ k ≤ b-a, 2*r ≤ |M (a+k) ω - M a ω|} ≤
      ENNReal.ofReal (∫ ω, max (|M b ω - M a ω| - r) 0 ∂P) at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hnn : 0 ≤ ∫ ω, max (|M b ω - M a ω| - r) 0 ∂P :=
    integral_nonneg fun _ ↦ le_max_right _ _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at h'
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  change r * (P {ω | ∃ k ≤ b-a, 2*r ≤ |M (a+k) ω-M a ω|}).toReal ≤ _
  have hcoe : ((R : ℝ≥0∞).toReal) = r := rfl
  rwa [hcoe] at h'

/-- Increment from the left to the right endpoint of a doubled regular-grid
block, evaluated at the discrete observation times. -/
noncomputable def blockIncrement {Ω : Type*} (M : ℕ → ℕ → Ω → ℝ) (m : ℕ)
    (j : Fin (m+1)) (n : ℕ) (ω : Ω) : ℝ :=
  M n (observation n (grid m ((j:ℕ)+2))) ω - M n (observation n (grid m j)) ω

/-- Functional tightness from scalar block increments. The input at each fixed
grid consists of limits of terminal overshoot expectations and a vanishing bound
on their sum. Neither tightness nor a path-space limit is assumed. -/
theorem martingale_tight_of_terminal_blocks {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → Path) (M : ℕ → ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hzero : ∀ n ω, X n ω zeroTime = 0)
    {F : ℕ → Filtration ℕ mΩ} (hM : ∀ n, Martingale (M n) (F n) (P : Measure Ω))
    (happ : ∀ r : ℝ, 0 < r → Tendsto
      (fun n ↦ (P : Measure Ω).real {ω | ∃ t, r < |X n ω t - M n (observation n t) ω|})
      atTop (𝓝 0))
    (hblocks : ∀ r : ℝ, 0 < r → ∃ T : ℕ → ℝ,
      Tendsto (fun m : ℕ ↦ ((m:ℝ)+1) * T m) atTop (𝓝 0) ∧
      ∀ m (j : Fin (m+1)), ∃ L : ℝ, L ≤ T m ∧
        Tendsto (fun n ↦ ∫ ω, max (|blockIncrement M m j n ω| - r) 0 ∂(P : Measure Ω))
          atTop (𝓝 L)) :
    IsTightMeasureSet {((p : ProbabilityMeasure Path) : Measure Path) |
      p ∈ Set.range (fun n ↦ P.map (X n))} := by
  classical
  apply path_laws_tight_of_anchored_moduli
  · intro n
    change (P : Measure Ω).map (X n) _ = 0
    have hm : MeasurableSet {f : Path | f zeroTime ≠ 0} :=
      (isClosed_eq (continuous_eval_const zeroTime) continuous_const).measurableSet.compl
    rw [Measure.map_apply (hX n) hm]
    have h : X n ⁻¹' {f : Path | f zeroTime ≠ 0} = ∅ := by ext ω; simp [hzero]
    rw [h, measure_empty]
  intro η hη ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have he' : 0 < (e : ℝ) := ENNReal.coe_pos.mp he
  let r := η / 6
  have hr : 0 < r := by dsimp [r]; positivity
  have hrη : 6*r = η := by dsimp [r]; ring
  obtain ⟨T, hT, hlim⟩ := hblocks r hr
  obtain ⟨m, hm⟩ := (hT.eventually_lt_const (mul_pos he' hr)).exists
  have hmpos : 0 < mesh m := by dsimp [mesh]; positivity
  refine ⟨mesh m, hmpos, ?_⟩
  choose L hL hLlim using hlim m
  have hs := (tendsto_finsetSum Finset.univ (fun j _ ↦ hLlim j)).div_const r
  have hsum : (∑ j, L j) / r < e := by
    apply (div_lt_iff₀ hr).mpr
    apply lt_of_le_of_lt _ hm
    calc
      _ ≤ ∑ _j : Fin (m+1), T m := Finset.sum_le_sum fun j _ ↦ hL j
      _ = _ := by simp
  have ht := (happ r hr).add hs
  rw [zero_add] at ht
  filter_upwards [ht.eventually_lt_const hsum] with n hn
  let A : Set Ω := {ω | ∃ t, r < |X n ω t - M n (observation n t) ω|}
  let a (j : Fin (m+1)) := observation n (grid m j)
  let b (j : Fin (m+1)) := observation n (grid m ((j:ℕ)+2))
  let B (j : Fin (m+1)) : Set Ω :=
    {ω | ∃ k ≤ b j-a j, 2*r ≤ |M n (a j+k) ω - M n (a j) ω|}
  have hbound (j : Fin (m+1)) : (P : Measure Ω).real (B j) ≤
      (∫ ω, max (|blockIncrement M m j n ω|-r) 0 ∂(P : Measure Ω)) / r :=
    excursion_probability (hM n) hr (a j) (b j)
      (observation_mono n (grid_mono m (Nat.le_add_right _ _)))
  have hrbound : (P : Measure Ω).real (X n ⁻¹' largeOscillation η (mesh m)) < e := by
    calc
      _ ≤ (P : Measure Ω).real (A ∪ ⋃ j, B j) := by
        rw [← hrη]
        exact measureReal_mono (largeOscillation_grid (X n) (M n) n m r)
      _ ≤ (P : Measure Ω).real A + (P : Measure Ω).real (⋃ j, B j) := measureReal_union_le _ _
      _ ≤ (P : Measure Ω).real A + ∑ j, (P : Measure Ω).real (B j) :=
        add_le_add_right (measureReal_iUnion_fintype_le B) _
      _ ≤ (P : Measure Ω).real A +
          (∑ j, ∫ ω, max (|blockIncrement M m j n ω|-r) 0 ∂(P : Measure Ω)) / r := by
        rw [Finset.sum_div]
        exact add_le_add_right (Finset.sum_le_sum (fun j _ ↦ hbound j)) _
      _ < e := hn
  change (P : Measure Ω).map (X n) _ ≤ ε
  rw [Measure.map_apply (hX n) (open_largeOscillation η (mesh m)).measurableSet,
    ← ofReal_measureReal]
  exact ((ENNReal.ofReal_le_ofReal hrbound.le).trans_eq ENNReal.ofReal_coe_nnreal).trans heε.le

end QuenchedKV.PathIdentification
end PartMartingalePath

section PartGaussianTail
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace QuenchedKV.GaussianTail

/-- The common Gaussian majorant for the excess beyond r on a doubled mesh interval. -/
noncomputable def blockExcess (v : ℝ≥0) (r : ℝ) (m : ℕ) : ℝ :=
  ∫ z, max (|z| * Real.sqrt (2/((m:ℝ)+1)) - r) 0 ∂gaussianReal 0 v

theorem blockExcess_nonneg (v : ℝ≥0) (r : ℝ) (m : ℕ) :
    0 ≤ blockExcess v r m := integral_nonneg fun _ ↦ le_max_right _ _

theorem total_blockExcess_tendsto (v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℕ ↦ ((m:ℝ)+1)*blockExcess v r m) atTop (𝓝 0) := by
  let b := fun m : ℕ ↦ Real.sqrt (((m:ℝ)+1)/2)
  have hpos m : 0 < b m := by dsimp [b]; positivity
  have hb : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num : (0:ℝ)<2))
  have hZ : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have ht := (PathIdentification.scaled_terminal_excess_tendsto_zero hZ hr hpos hb).const_mul 2
  rw [mul_zero] at ht
  refine ht.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  have he : Real.sqrt (2/((m:ℝ)+1)) = (b m)⁻¹ := by
    rw [show (2/((m:ℝ)+1)) = (((m:ℝ)+1)/2)⁻¹ by rw [inv_div], Real.sqrt_inv]
  have hs : b m ^ 2 = ((m:ℝ)+1)/2 := Real.sq_sqrt (by positivity)
  dsimp only [blockExcess,id_eq]
  rw [he,← mul_assoc,hs]
  simp only [div_eq_mul_inv]
  ring

theorem integrable_excess (v : ℝ≥0) (r c : ℝ) :
    Integrable (fun z ↦ max (|z| * c - r) 0) (gaussianReal 0 v) := by
  have hi : Integrable id (gaussianReal 0 v) := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable (by norm_num)
  exact (((hi.abs.mul_const c).sub (integrable_const r)).pos_part)

/-- An interval with variance v·s is dominated by the common excess for
s ≤ 2/(m+1). This also covers zero variance and zero-length blocks. -/
theorem block_bound (v : ℝ≥0) (s : ℝ≥0) (m : ℕ) (r : ℝ)
    (hs : (s:ℝ) ≤ 2/((m:ℝ)+1)) :
    (∫ z, max (|z| - r) 0 ∂gaussianReal 0 (v*s)) ≤ blockExcess v r m := by
  have hm : (gaussianReal 0 v).map (fun z : ℝ ↦ z * Real.sqrt s) = gaussianReal 0 (v*s) := by
    rw [gaussianReal_map_mul_const, mul_zero]
    congr 1
    rw [mul_comm]
    congr 1
    ext
    exact Real.sq_sqrt s.2
  rw [← hm,integral_map (by fun_prop) (by fun_prop)]
  have hn := Real.sqrt_nonneg (s:ℝ)
  simp only [abs_mul,abs_of_nonneg hn]
  apply integral_mono (integrable_excess v r _) (integrable_excess v r _)
  intro z
  exact max_le_max_right _ (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hs) (abs_nonneg z)) _)

end QuenchedKV.GaussianTail
end PartGaussianTail

section PartScalarDependency
/-! ## Scalar martingale central limit theorem
The next five source modules are copyright (c) 2026 Rémy Degenne and are released
under the Apache License, Version 2.0, reproduced at the end of this section.
Source: https://github.com/RemyDegenne/Yagouti2026Response/tree/f2dc9ff7e3f13296be80e8cbf9edfef608fe9189/AlphaRAR/ForLMLExplore
Modifications in this file: the modules are combined, Mathlib imports are
collected together, and module exposure commands are replaced by local sections.
-/
/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


/-!
# Indistinguishable processes

A process defined through conditional expectations is only ever pinned down up to null sets, so
every uniqueness statement about one is a statement up to `Indistinguishable`: almost surely, the
two processes agree at every time.

This is the relation the uniqueness theorems of such processes are stated up to —
`AlphaRAR.predQuadVar` among them — which is why it lives in a file of its own rather than beside
any one of them.
-/

section

open MeasureTheory

namespace AlphaRAR

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ι E : Type*} {A B : ι → Ω → E}

/-- Two processes are **indistinguishable**: almost surely they agree at every time — one null set
for the whole path, not one per time.

Over a countable index this is no stronger than agreeing a.e. at each fixed time
(`Indistinguishable.of_forall_ae_eq`), but it is the statement about paths, which is what a
uniqueness claim for a *process* should say.

A structure rather than an abbreviation because a characterization reads the "up to what" off the
head of a uniqueness statement, and an unfolded `∀ᵐ`/`∀` has none. -/
structure Indistinguishable (μ : Measure Ω) (A B : ι → Ω → E) : Prop where
  /-- Almost surely, the two processes agree at every time. -/
  ae_forall_eq : ∀ᵐ ω ∂μ, ∀ i, A i ω = B i ω

/-- Indistinguishable processes agree a.e. at each fixed time. -/
lemma Indistinguishable.ae_eq (h : Indistinguishable μ A B) (i : ι) : A i =ᵐ[μ] B i := by
  filter_upwards [h.ae_forall_eq] with ω hω using hω i

/-- Over a countable index, agreeing a.e. at each fixed time upgrades to indistinguishability: the
exceptional sets are countably many, so their union is still null. -/
lemma Indistinguishable.of_forall_ae_eq [Countable ι] (h : ∀ i, A i =ᵐ[μ] B i) :
    Indistinguishable μ A B :=
  ⟨ae_all_iff.mpr h⟩

lemma Indistinguishable.refl (μ : Measure Ω) (A : ι → Ω → E) : Indistinguishable μ A A :=
  ⟨.of_forall fun _ _ ↦ rfl⟩

lemma Indistinguishable.symm (h : Indistinguishable μ A B) : Indistinguishable μ B A := by
  refine ⟨?_⟩
  filter_upwards [h.ae_forall_eq] with ω hω i using (hω i).symm

lemma Indistinguishable.trans {C : ι → Ω → E} (h : Indistinguishable μ A B)
    (h' : Indistinguishable μ B C) : Indistinguishable μ A C := by
  refine ⟨?_⟩
  filter_upwards [h.ae_forall_eq, h'.ae_forall_eq] with ω hω hω' i using (hω i).trans (hω' i)

end AlphaRAR

end

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


/-!
# Predictable quadratic variation

For a square-integrable martingale `M`, the predictable quadratic variation `⟨M⟩` is the
predictable part of the submartingale `M²` in its Doob decomposition
(`MeasureTheory.predictablePart`): `⟨M⟩_0 = 0` and `⟨M⟩_{n+1} - ⟨M⟩_n = μ[(M_{n+1} - M_n)² | ℱ_n]`,
so `⟨M⟩` is nondecreasing and predictable, and `M² - ⟨M⟩` is a martingale. This file is the API of
`⟨M⟩` for `ℕ`-indexed processes.

## Main definitions and results

* `AlphaRAR.predQuadVar`: the predictable quadratic variation `⟨M⟩`.
* `AlphaRAR.predQuadVar_succ_sub_eq`: the increment formula `Δ⟨M⟩_n = μ[(ΔM_n)² | ℱ_n]`, and its
  summed form `AlphaRAR.predQuadVar_ae_eq_sum`: `⟨M⟩_n = ∑_{i<n} μ[(ΔM_i)² | ℱ_i]`.
* `AlphaRAR.predQuadVar_mono`, `AlphaRAR.predQuadVar_nonneg`, `AlphaRAR.predQuadVar_le_of_bound`:
  `⟨M⟩` is nondecreasing and nonnegative, and `⟨M⟩_n ≤ c² n` when `|ΔM_i| ≤ c`.
* `AlphaRAR.stronglyAdapted_predQuadVar`, `AlphaRAR.isStronglyPredictable_predQuadVar`: `⟨M⟩` is
  adapted and predictable.
* `AlphaRAR.martingale_sq_sub_predQuadVar`, `AlphaRAR.submartingale_sq`: `M² - ⟨M⟩` is a
  martingale, `M²` is a submartingale.
* `AlphaRAR.indistinguishable_predQuadVar`: the characterization of `⟨M⟩` — it is the process that
  is predictable, null at `0`, and compensates `M²`, and nothing else is, up to
  indistinguishability.
* `AlphaRAR.integral_sq_eq_integral_predQuadVar`,
  `AlphaRAR.integral_sq_eq_sum_integral_increment_sq`: the discrete Itô isometry
  `E[M_n²] = E[⟨M⟩_n] = ∑_{k<n} E[(ΔM_k)²]`.
* `AlphaRAR.martingale_mul`, `AlphaRAR.predQuadVar_add_of_martingale_mul`: the product of
  conditionally orthogonal martingales is a martingale, and `⟨M + N⟩ = ⟨M⟩ + ⟨N⟩` for them.

## Integrability hypotheses

The increment formula at step `n` needs exactly `(ΔM_n)² ∈ L¹` and `M_n ΔM_n ∈ L¹`, and the
one-step lemmas (`predQuadVar_succ_sub_eq`, `predQuadVar_le_succ`) ask for exactly that, as
`hd2 : MemLp (ΔM_n) 2 μ` and `hprod : Integrable (M_n * ΔM_n) μ`. Both follow from
`M_n, M_{n+1} ∈ L²` (`memLp_increment`, `integrable_mul_increment`) and from an a.e. bound on
`ΔM_n` (`memLp_increment_of_bound`, `integrable_mul_increment_of_bound`). The lemmas about the whole
path assume a square-integrable martingale, `hM2 : ∀ n, MemLp (M n) 2 μ`, which
`Martingale.memLp_of_abs_increment_le` supplies for a martingale null at `0` with bounded
increments.
-/

section

open MeasureTheory Finset
open scoped ENNReal

namespace AlphaRAR

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}

/-! ### Martingale increments -/

/-- **A martingale increment has vanishing conditional expectation**: for `i ≤ j`,
`μ[M j - M i | ℱ i] = 0` a.e. This is the martingale property (`Martingale.condExp_ae_eq`)
restated for the increment, which is the form every computation with increments needs. -/
lemma _root_.MeasureTheory.Martingale.condExp_sub_ae_eq_zero {ι E : Type*} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι m0}
    {N : ι → Ω → E} (hN : Martingale N ℱ μ) {i j : ι} (hij : i ≤ j) :
    μ[N j - N i | ℱ i] =ᵐ[μ] 0 := by
  have h1 : μ[N j - N i | ℱ i] =ᵐ[μ] μ[N j | ℱ i] - μ[N i | ℱ i] :=
    condExp_sub (hN.integrable j) (hN.integrable i) _
  filter_upwards [h1, hN.condExp_ae_eq hij, hN.condExp_ae_eq (le_refl i)] with ω e1 e2 e3
  simp only [Pi.sub_apply, Pi.zero_apply, e1, e2, e3, sub_self]

/-- **A martingale has constant expectation**: `∫ N i = ∫ N j` for `i ≤ j`. This is
`Martingale.setIntegral_eq` on the whole space. -/
lemma _root_.MeasureTheory.Martingale.integral_eq {ι E : Type*} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι m0}
    [SigmaFiniteFiltration μ ℱ] {N : ι → Ω → E} (hN : Martingale N ℱ μ) {i j : ι} (hij : i ≤ j) :
    ∫ ω, N i ω ∂μ = ∫ ω, N j ω ∂μ := by
  simpa using hN.setIntegral_eq hij MeasurableSet.univ

/-- **The cross term is integrable** for a square-integrable process: `Mₙ·ΔMₙ ∈ L¹` by
Cauchy–Schwarz. -/
lemma integrable_mul_increment {n : ℕ} (hMn : MemLp (M n) 2 μ) (hMn1 : MemLp (M (n + 1)) 2 μ) :
    Integrable (M n * (M (n + 1) - M n)) μ :=
  hMn.integrable_mul (hMn1.sub hMn)

/-- **The increment of a square-integrable process is square-integrable.** -/
lemma memLp_increment {n : ℕ} (hMn : MemLp (M n) 2 μ) (hMn1 : MemLp (M (n + 1)) 2 μ) :
    MemLp (fun ω ↦ M (n + 1) ω - M n ω) 2 μ :=
  hMn1.sub hMn

/-- **The cross term is integrable** for a process with an a.e. bounded increment: `Mₙ ∈ L¹` and
`ΔMₙ ∈ L^∞`. This asks less than `integrable_mul_increment`, which needs `Mₙ ∈ L²`. -/
lemma integrable_mul_increment_of_bound {n : ℕ} {c : ℝ} (hMn : Integrable (M n) μ)
    (hMn1 : AEStronglyMeasurable (M (n + 1)) μ)
    (hb : ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    Integrable (M n * (M (n + 1) - M n)) μ :=
  hMn.mul_bdd (hMn1.sub hMn.aestronglyMeasurable)
    (by filter_upwards [hb] with ω h; simpa [Real.norm_eq_abs] using h)

/-- **An a.e. bounded increment lies in every `Lᵖ`**, on a finite measure. In particular
`ΔMₙ ∈ L²`, which is the form the quadratic variation needs, and it asks less than
`memLp_increment`, which needs `Mₙ ∈ L²`. -/
lemma memLp_increment_of_bound [IsFiniteMeasure μ] {n : ℕ} {c : ℝ} {p : ℝ≥0∞}
    (hMn : AEStronglyMeasurable (M n) μ) (hMn1 : AEStronglyMeasurable (M (n + 1)) μ)
    (hb : ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c) :
    MemLp (fun ω ↦ M (n + 1) ω - M n ω) p μ :=
  .of_bound (hMn1.sub hMn) c (by filter_upwards [hb] with ω h; rwa [Real.norm_eq_abs])

/-- **A martingale with `M 0 = 0` and a.e. bounded increments lies in every `Lᵖ`** on a finite
measure: telescoping the increments, `|Mₙ| ≤ n c` a.e. This is what lets the exponential
supermartingale and the laws of the iterated logarithm assume only the increment bound. -/
lemma _root_.MeasureTheory.Martingale.memLp_of_abs_increment_le [IsFiniteMeasure μ]
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {c : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, |M (i + 1) ω - M i ω| ≤ c) {p : ℝ≥0∞} (n : ℕ) :
    MemLp (M n) p μ := by
  refine MemLp.of_bound ((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
    ((n : ℝ) * c) ?_
  filter_upwards [ae_all_iff.mpr hb, hM0] with ω hbω hM0ω
  simp only [Pi.zero_apply] at hM0ω
  rw [Real.norm_eq_abs]
  have htel : (∑ k ∈ range n, (M (k + 1) ω - M k ω)) = M n ω := by
    rw [sum_range_sub (M · ω) n, hM0ω, sub_zero]
  calc |M n ω| = |∑ k ∈ range n, (M (k + 1) ω - M k ω)| := by rw [htel]
    _ ≤ ∑ k ∈ range n, |M (k + 1) ω - M k ω| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n, c := sum_le_sum fun k _ ↦ hbω k
    _ = n * c := by rw [sum_const, card_range, nsmul_eq_mul]

/-! ### Definition and algebra -/

/-- The **predictable quadratic variation** `⟨M⟩` of a process `M`, defined as the
predictable part of `M²` in its Doob decomposition. -/
noncomputable def predQuadVar (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : ℕ → Ω → ℝ :=
  predictablePart (M · ^ 2) ℱ μ

/-- `⟨M⟩_n` is the defining sum `∑_{i<n} μ[M_{i+1}² - M_i² | ℱ_i]`. For a martingale the summands
simplify to `μ[(ΔM_i)² | ℱ_i]` (`predQuadVar_ae_eq_sum`). -/
lemma predQuadVar_eq_sum (n : ℕ) :
    predQuadVar M ℱ μ n
      = ∑ i ∈ range n, μ[(fun ω ↦ M (i + 1) ω ^ 2) - fun ω ↦ M i ω ^ 2 | ℱ i] := rfl

@[simp]
lemma predQuadVar_zero : predQuadVar M ℱ μ 0 = 0 := predictablePart_zero

@[simp]
lemma predQuadVar_zero_apply (ω : Ω) : predQuadVar M ℱ μ 0 ω = 0 := by
  rw [predQuadVar_zero, Pi.zero_apply]

/-- `⟨M⟩_{n+1} = ⟨M⟩_n + μ[M_{n+1}² - M_n² | ℱ_n]`: the one-step form of the defining sum, before
the martingale simplification of the cross term (`predQuadVar_succ_sub_eq`). -/
lemma predQuadVar_add_one (n : ℕ) :
    predQuadVar M ℱ μ (n + 1)
      = predQuadVar M ℱ μ n + μ[(fun ω ↦ M (n + 1) ω ^ 2) - fun ω ↦ M n ω ^ 2 | ℱ n] :=
  predictablePart_add_one n

/-- The predictable quadratic variation is invariant under negation: `⟨-M⟩ = ⟨M⟩`, since
`(-M)² = M²` pointwise. -/
@[simp]
lemma predQuadVar_neg (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    predQuadVar (-M) ℱ μ = predQuadVar M ℱ μ := by simp [predQuadVar]

/-- **Scaling**: `⟨c • M⟩ = c² ⟨M⟩` a.e., since `(c M)² = c² M²` pointwise and the predictable part
is linear (`predictablePart_smul`). -/
lemma predQuadVar_const_smul (c : ℝ) (n : ℕ) :
    predQuadVar (c • M) ℱ μ n =ᵐ[μ] c ^ 2 • predQuadVar M ℱ μ n := by
  have h : ((c • M) · ^ 2) = c ^ 2 • (M · ^ 2) := by ext; simp [mul_pow]
  rw [predQuadVar, h]
  exact predictablePart_smul (c ^ 2) n

/-! ### Measurability

`⟨M⟩` is adapted and predictable: `⟨M⟩_{n+1}` is already `ℱ_n`-measurable, being a sum of
conditional expectations given `ℱ_0, …, ℱ_n`. No hypothesis on `M` is needed. -/

lemma stronglyAdapted_predQuadVar : StronglyAdapted ℱ (predQuadVar M ℱ μ) :=
  stronglyAdapted_predictablePart' (f := (M · ^ 2))

lemma stronglyMeasurable_predQuadVar_succ (n : ℕ) :
    StronglyMeasurable[ℱ n] (predQuadVar M ℱ μ (n + 1)) :=
  stronglyAdapted_predictablePart (f := (M · ^ 2)) n

lemma isStronglyPredictable_predQuadVar : IsStronglyPredictable ℱ (predQuadVar M ℱ μ) :=
  isPredictable_predictablePart (f := (M · ^ 2))

/-- **`⟨M⟩ n` is integrable**, being a finite sum of conditional expectations. -/
@[fun_prop]
lemma integrable_predQuadVar (n : ℕ) : Integrable (predQuadVar M ℱ μ n) μ := by
  rw [predQuadVar_eq_sum]
  exact integrable_finsetSum' _ fun _ _ ↦ integrable_condExp

/-! ### The increment formula -/

/-- **Increment of the quadratic variation.**
For a martingale `M`, the increment of `⟨M⟩` is the conditional second moment of
the increment of `M`: `⟨M⟩ (n+1) - ⟨M⟩ n = μ[(M (n+1) - M n)² | ℱ n]` a.e.
(the cross term `2 Mₙ ΔMₙ` vanishes by the martingale property). -/
lemma predQuadVar_succ_sub_eq (hM : Martingale M ℱ μ) (n : ℕ)
    (hd2 : MemLp (fun ω ↦ M (n + 1) ω - M n ω) 2 μ)
    (hprod : Integrable (M n * (M (n + 1) - M n)) μ) :
    predQuadVar M ℱ μ (n + 1) - predQuadVar M ℱ μ n
      =ᵐ[μ] μ[fun ω ↦ (M (n + 1) ω - M n ω) ^ 2 | ℱ n] := by
  -- `M(n+1)² - Mₙ² = (M(n+1) - Mₙ)² + (Mₙ ΔMₙ + Mₙ ΔMₙ)` pointwise.
  have hfun : ((fun ω ↦ M (n + 1) ω ^ 2) - fun ω ↦ M n ω ^ 2)
      = (fun ω ↦ (M (n + 1) ω - M n ω) ^ 2)
        + (M n * (M (n + 1) - M n) + M n * (M (n + 1) - M n)) := by ext; simp; ring
  rw [predQuadVar_add_one, add_sub_cancel_left, hfun]
  -- the cross term has conditional expectation `0`.
  have hcross : μ[M n * (M (n + 1) - M n) + M n * (M (n + 1) - M n) | ℱ n] =ᵐ[μ] 0 := by
    have hcd : μ[M (n + 1) - M n | ℱ n] =ᵐ[μ] 0 := hM.condExp_sub_ae_eq_zero (Nat.le_succ n)
    have hpull : μ[M n * (M (n + 1) - M n) | ℱ n] =ᵐ[μ] M n * μ[M (n + 1) - M n | ℱ n] :=
      condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable n) hprod
        ((hM.integrable (n + 1)).sub (hM.integrable n))
    refine (condExp_add hprod hprod (ℱ n)).trans ?_
    filter_upwards [hpull, hcd] with ω ep ec
    have hz : μ[M (n + 1) - M n | ℱ n] ω = 0 := by simpa using ec
    simp only [Pi.add_apply, Pi.zero_apply, ep, Pi.mul_apply, hz, mul_zero, add_zero]
  refine (condExp_add hd2.integrable_sq (hprod.add hprod) (ℱ n)).trans ?_
  filter_upwards [hcross] with ω e
  simp [e]

/-- **`⟨M⟩` is non-decreasing.**
The quadratic variation of a martingale increases, since its increment is a
conditional second moment, hence nonnegative. -/
lemma predQuadVar_le_succ (hM : Martingale M ℱ μ) (n : ℕ)
    (hd2 : MemLp (fun ω ↦ M (n + 1) ω - M n ω) 2 μ)
    (hprod : Integrable (M n * (M (n + 1) - M n)) μ) :
    predQuadVar M ℱ μ n ≤ᵐ[μ] predQuadVar M ℱ μ (n + 1) := by
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ (M (n + 1) ω - M n ω) ^ 2 | ℱ n] :=
    condExp_nonneg (by filter_upwards with ω; positivity)
  filter_upwards [predQuadVar_succ_sub_eq hM n hd2 hprod, hnn] with ω e hn
  simp only [Pi.sub_apply, Pi.zero_apply] at e hn
  grind

/-- **`⟨M⟩` is monotone.** Almost surely the whole path `n ↦ ⟨M⟩ n ω` is nondecreasing, since
each increment is a conditional second moment (hence nonnegative, `predQuadVar_le_succ`). -/
lemma predQuadVar_mono (hM : Martingale M ℱ μ) (hM2 : ∀ n, MemLp (M n) 2 μ) :
    ∀ᵐ ω ∂μ, Monotone (predQuadVar M ℱ μ · ω) := by
  filter_upwards [ae_all_iff.mpr fun n ↦ predQuadVar_le_succ hM n
    (memLp_increment (hM2 n) (hM2 (n + 1))) (integrable_mul_increment (hM2 n) (hM2 (n + 1)))]
    with ω hω
  exact monotone_nat_of_le_succ fun n ↦ hω n

/-- **The predictable quadratic variation is nonnegative.** Since `⟨M⟩ 0 = 0` and `⟨M⟩` is
nondecreasing (`predQuadVar_mono`), `0 ≤ ⟨M⟩ n` a.e. -/
lemma predQuadVar_nonneg (hM : Martingale M ℱ μ) (hM2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    0 ≤ᵐ[μ] predQuadVar M ℱ μ n := by
  filter_upwards [predQuadVar_mono hM hM2] with ω hmono
  simpa using hmono (Nat.zero_le n)

/-- **The textbook formula**: `⟨M⟩_n = ∑_{i<n} μ[(ΔM_i)² | ℱ_i]` a.e., for a square-integrable
martingale. -/
lemma predQuadVar_ae_eq_sum (hM : Martingale M ℱ μ) (hM2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    predQuadVar M ℱ μ n =ᵐ[μ] ∑ i ∈ range n, μ[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] := by
  rw [predQuadVar_eq_sum]
  refine eventuallyEq_sum fun i _ ↦ ?_
  have h := predQuadVar_succ_sub_eq hM i (memLp_increment (hM2 i) (hM2 (i + 1)))
    (integrable_mul_increment (hM2 i) (hM2 (i + 1)))
  rwa [predQuadVar_add_one, add_sub_cancel_left] at h

/-! ### Telescoping

`⟨M⟩_0 = 0`, so `⟨M⟩_n` is the sum of its increments, and a.e. bounds on the increments become
a.s. bounds on the whole path. -/

/-- `⟨M⟩_n = ∑_{k<n} (⟨M⟩_{k+1} - ⟨M⟩_k)`, pointwise. -/
lemma predQuadVar_eq_sum_succ_sub (n : ℕ) (ω : Ω) :
    predQuadVar M ℱ μ n ω
      = ∑ k ∈ range n, (predQuadVar M ℱ μ (k + 1) ω - predQuadVar M ℱ μ k ω) := by
  rw [sum_range_sub (predQuadVar M ℱ μ · ω), predQuadVar_zero_apply, sub_zero]

/-- **Upper bounds on the increments bound the path**: if `⟨M⟩_{k+1} - ⟨M⟩_k ≤ v k` a.e. for
every `k`, then a.s. `⟨M⟩_n ≤ ∑_{k<n} v k` for every `n`. -/
lemma predQuadVar_le_sum_of_succ_sub_le {v : ℕ → Ω → ℝ}
    (h : ∀ k, ∀ᵐ ω ∂μ, predQuadVar M ℱ μ (k + 1) ω - predQuadVar M ℱ μ k ω ≤ v k ω) :
    ∀ᵐ ω ∂μ, ∀ n, predQuadVar M ℱ μ n ω ≤ ∑ k ∈ range n, v k ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hω n
  rw [predQuadVar_eq_sum_succ_sub]
  exact sum_le_sum fun k _ ↦ hω k

/-- **Lower bounds on the increments bound the path**: if `v k ≤ ⟨M⟩_{k+1} - ⟨M⟩_k` a.e. for
every `k`, then a.s. `∑_{k<n} v k ≤ ⟨M⟩_n` for every `n`. -/
lemma sum_le_predQuadVar_of_le_succ_sub {v : ℕ → Ω → ℝ}
    (h : ∀ k, ∀ᵐ ω ∂μ, v k ω ≤ predQuadVar M ℱ μ (k + 1) ω - predQuadVar M ℱ μ k ω) :
    ∀ᵐ ω ∂μ, ∀ n, ∑ k ∈ range n, v k ω ≤ predQuadVar M ℱ μ n ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hω n
  rw [predQuadVar_eq_sum_succ_sub]
  exact sum_le_sum fun k _ ↦ hω k

/-- **Linear upper bound on `⟨M⟩` for bounded increments.** If `|ΔM_i| ≤ c` a.e., then each
increment `⟨M⟩_{k+1} - ⟨M⟩_k = μ[(ΔM_k)² | ℱ_k]` is at most `c²`, so `⟨M⟩_n ≤ c² n` a.s. No
square-integrability of `M` itself is needed: the bound on `ΔM_k` supplies the integrability the
increment formula asks for. -/
lemma predQuadVar_le_of_bound [IsFiniteMeasure μ] (hM : Martingale M ℱ μ) {c : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, |M (i + 1) ω - M i ω| ≤ c) :
    ∀ᵐ ω ∂μ, ∀ n, predQuadVar M ℱ μ n ω ≤ c ^ 2 * n := by
  have hae : ∀ n, AEStronglyMeasurable (M n) μ := fun n ↦ (hM.integrable n).aestronglyMeasurable
  have hstep : ∀ k, ∀ᵐ ω ∂μ,
      predQuadVar M ℱ μ (k + 1) ω - predQuadVar M ℱ μ k ω ≤ c ^ 2 := fun k ↦ by
    have hd2 : MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 μ :=
      memLp_increment_of_bound (hae k) (hae (k + 1)) (hb k)
    have hcond : μ[fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ c ^ 2 := by
      have h := condExp_mono (m := ℱ k) hd2.integrable_sq (integrable_const (c ^ 2)) <| by
        filter_upwards [hb k] with ω h
        exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
      rwa [condExp_const (ℱ.le k)] at h
    filter_upwards [predQuadVar_succ_sub_eq hM k hd2
      (integrable_mul_increment_of_bound (hM.integrable k) (hae (k + 1)) (hb k)), hcond]
      with ω e ec
    rw [Pi.sub_apply] at e
    rw [e]
    exact ec
  filter_upwards [predQuadVar_le_sum_of_succ_sub_le hstep] with ω hω n
  exact (hω n).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul, mul_comm])

/-! ### The Doob decomposition of `M²` -/

/-- **`M² - ⟨M⟩` is a martingale.**
For an adapted process `M` with square-integrable values, `M² - ⟨M⟩` is a
martingale, being the martingale part of `M²` in its Doob decomposition. -/
lemma martingale_sq_sub_predQuadVar [IsFiniteMeasure μ]
    (hM : StronglyAdapted ℱ M) (hM2 : ∀ n, MemLp (M n) 2 μ) :
    Martingale (fun n ↦ (fun ω ↦ M n ω ^ 2) - predQuadVar M ℱ μ n) ℱ μ :=
  martingale_martingalePart (fun n ↦ (hM n).pow 2) (fun n ↦ (hM2 n).integrable_sq)

/-- **The square of a martingale is a submartingale.** For a square-integrable martingale `M`,
`μ[M_{n+1}² | ℱ_n] = M_n² + μ[(ΔM_n)² | ℱ_n] ≥ M_n²`. This is Doob's `L²` submartingale, the input
to Doob's maximal inequality. -/
lemma submartingale_sq [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    (hM2 : ∀ n, MemLp (M n) 2 μ) :
    Submartingale (fun n ω ↦ M n ω ^ 2) ℱ μ := by
  refine submartingale_nat (fun n ↦ (hM.stronglyAdapted n).pow 2) (fun n ↦ (hM2 n).integrable_sq)
    fun i ↦ ?_
  -- `μ[M_{i+1}² - M_i² | ℱ_i] = Δ⟨M⟩_i = μ[(ΔM_i)² | ℱ_i] ≥ 0`.
  have hnn : 0 ≤ᵐ[μ] μ[(fun ω ↦ M (i + 1) ω ^ 2) - fun ω ↦ M i ω ^ 2 | ℱ i] := by
    have h := predQuadVar_succ_sub_eq hM i (memLp_increment (hM2 i) (hM2 (i + 1)))
      (integrable_mul_increment (hM2 i) (hM2 (i + 1)))
    rw [predQuadVar_add_one, add_sub_cancel_left] at h
    exact (condExp_nonneg (by filter_upwards with ω; positivity)).trans h.symm.le
  have hsub : μ[(fun ω ↦ M (i + 1) ω ^ 2) - fun ω ↦ M i ω ^ 2 | ℱ i]
      =ᵐ[μ] μ[fun ω ↦ M (i + 1) ω ^ 2 | ℱ i] - fun ω ↦ M i ω ^ 2 := by
    refine (condExp_sub (hM2 (i + 1)).integrable_sq (hM2 i).integrable_sq _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le i) (f := fun ω ↦ M i ω ^ 2)
      ((hM.stronglyAdapted i).pow 2) (hM2 i).integrable_sq]
  filter_upwards [hnn, hsub] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2
  linarith

/-! ### Characterization

`predQuadVar` is *defined* by a formula — the Doob predictable part of `M²` — and a formula is not
a reason to call it a quadratic variation. What is: `⟨M⟩` is the process that is predictable,
starts at `0`, and **compensates** `M²`, meaning `M² - ⟨M⟩` is a martingale. The compensator
property is the content; predictability and `⟨M⟩₀ = 0` are what make it pin `⟨M⟩` down, and they
do so exactly, up to `Indistinguishable`.

The theorem below states it: its hypotheses on `A` are the property, and `⟨M⟩` has it by the
lemmas above (`martingale_sq_sub_predQuadVar`, `isStronglyPredictable_predQuadVar`,
`predQuadVar_zero`, `integrable_predQuadVar`). -/

/-- **`⟨M⟩` is the unique compensator of `M²`**: any `A` that is predictable, null at `0`,
integrable, and such that `M² - A` is a martingale, is indistinguishable from `⟨M⟩`. This is the
uniqueness of the Doob decomposition (`predictablePart_add_ae_eq`) applied to the martingale
`M² - A` and the predictable process `A`, which gives one null set per time; the index is `ℕ`, so
that is already indistinguishability.

Uniqueness needs nothing of `M`; that `⟨M⟩` itself has the property needs `M` adapted and square
integrable, the hypotheses of `martingale_sq_sub_predQuadVar`. -/
lemma indistinguishable_predQuadVar [IsFiniteMeasure μ] {A : ℕ → Ω → ℝ}
    (hmart : Martingale (fun n ↦ (fun ω ↦ M n ω ^ 2) - A n) ℱ μ)
    (hpred : IsStronglyPredictable ℱ A) (hzero : A 0 = 0) (hint : ∀ n, Integrable (A n) μ) :
    Indistinguishable μ A (predQuadVar M ℱ μ) := by
  -- `M²` is the sum of the martingale `M² - A` and the predictable process `A`.
  have hsum : (fun n ↦ (fun ω ↦ M n ω ^ 2) - A n) + A = fun n ↦ M n ^ 2 := by
    funext n ω
    simp
  refine .of_forall_ae_eq fun n ↦ ?_
  have h := predictablePart_add_ae_eq (ℱ := ℱ) (μ := μ) hmart
    (fun n ↦ hpred.measurable_add_one n) hzero hint n
  rw [hsum] at h
  exact h.symm

/-! ### The discrete Itô isometry -/

/-- **Discrete Itô isometry, general form**: `E[M_n²] = E[M_0²] + E[⟨M⟩_n]` for an adapted
square-integrable process, since the martingale `M² - ⟨M⟩` has constant expectation and
`⟨M⟩_0 = 0`. -/
lemma integral_sq_eq_integral_sq_zero_add_integral_predQuadVar [IsFiniteMeasure μ]
    (hM : StronglyAdapted ℱ M) (hM2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, M n ω ^ 2 ∂μ = ∫ ω, M 0 ω ^ 2 ∂μ + ∫ ω, predQuadVar M ℱ μ n ω ∂μ := by
  have h := (martingale_sq_sub_predQuadVar hM hM2).integral_eq (Nat.zero_le n)
  simp only [Pi.sub_apply, predQuadVar_zero_apply, sub_zero] at h
  rw [integral_sub (hM2 n).integrable_sq (integrable_predQuadVar n)] at h
  linarith

/-- **Expected quadratic variation equals the second moment.**
For an adapted, square-integrable process `M` with `M 0 = 0` a.e., `E[M n ²] = E[⟨M⟩ n]`. This
is the discrete Itô isometry: `M² - ⟨M⟩` is a martingale starting at `0`, so its expectation
stays `0`. -/
lemma integral_sq_eq_integral_predQuadVar [IsFiniteMeasure μ]
    (hM : StronglyAdapted ℱ M) (hM2 : ∀ n, MemLp (M n) 2 μ)
    (hM0 : M 0 =ᵐ[μ] 0) (n : ℕ) :
    ∫ ω, M n ω ^ 2 ∂μ = ∫ ω, predQuadVar M ℱ μ n ω ∂μ := by
  have h0 : ∫ ω, M 0 ω ^ 2 ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hM0] with ω hω
    simp [hω]
  rw [integral_sq_eq_integral_sq_zero_add_integral_predQuadVar hM hM2 n, h0, zero_add]

/-- **Integrated increment of `⟨M⟩`.** The expected increment of the quadratic
variation is the second moment of the martingale increment:
`E[⟨M⟩ (n+1)] - E[⟨M⟩ n] = E[(ΔM (n+1))²]`. -/
lemma integral_predQuadVar_succ_sub [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, predQuadVar M ℱ μ (n + 1) ω ∂μ - ∫ ω, predQuadVar M ℱ μ n ω ∂μ
      = ∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ := by
  have h1 := predQuadVar_succ_sub_eq hM n (memLp_increment (hM2 n) (hM2 (n + 1)))
    (integrable_mul_increment (hM2 n) (hM2 (n + 1)))
  calc ∫ ω, predQuadVar M ℱ μ (n + 1) ω ∂μ - ∫ ω, predQuadVar M ℱ μ n ω ∂μ
      = ∫ ω, (predQuadVar M ℱ μ (n + 1) ω - predQuadVar M ℱ μ n ω) ∂μ :=
        (integral_sub (integrable_predQuadVar (n + 1)) (integrable_predQuadVar n)).symm
    _ = ∫ ω, (μ[fun ω ↦ (M (n + 1) ω - M n ω) ^ 2 | ℱ n]) ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h1] with ω hω
        simpa [Pi.sub_apply] using hω
    _ = ∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ := integral_condExp (ℱ.le n)

/-- **`E[⟨M⟩_n] = ∑_{k<n} E[(ΔM_k)²]`**, telescoping `integral_predQuadVar_succ_sub`. -/
lemma integral_predQuadVar_eq_sum [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, predQuadVar M ℱ μ n ω ∂μ = ∑ k ∈ range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := by
  calc ∫ ω, predQuadVar M ℱ μ n ω ∂μ
      = ∑ k ∈ range n,
          (∫ ω, predQuadVar M ℱ μ (k + 1) ω ∂μ - ∫ ω, predQuadVar M ℱ μ k ω ∂μ) := by
        rw [sum_range_sub (fun k ↦ ∫ ω, predQuadVar M ℱ μ k ω ∂μ)]
        simp
    _ = ∑ k ∈ range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ :=
        sum_congr rfl fun k _ ↦ integral_predQuadVar_succ_sub hM hM2 k

/-- **Orthogonality of increments**: `E[M_n²] = ∑_{k<n} E[(ΔM_k)²]` for a square-integrable
martingale null at `0`. -/
lemma integral_sq_eq_sum_integral_increment_sq [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (hM0 : M 0 =ᵐ[μ] 0) (n : ℕ) :
    ∫ ω, M n ω ^ 2 ∂μ = ∑ k ∈ range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := by
  rw [integral_sq_eq_integral_predQuadVar hM.stronglyAdapted hM2 hM0,
    integral_predQuadVar_eq_sum hM hM2]

/-- **Martingale `L²` growth bound.**
If every increment has second moment `≤ σ²`, then `E[M n ²] ≤ σ² n`. This is the
discrete Itô isometry combined with the telescoping of `⟨M⟩`. -/
lemma integral_sq_le_of_increment_bound [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (hM0 : M 0 =ᵐ[μ] 0) (σ2 : ℝ)
    (hinc : ∀ n, ∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ ≤ σ2) (n : ℕ) :
    ∫ ω, M n ω ^ 2 ∂μ ≤ σ2 * n := by
  rw [integral_sq_eq_sum_integral_increment_sq hM hM2 hM0]
  calc ∑ k ∈ range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ
      ≤ ∑ _k ∈ range n, σ2 := sum_le_sum fun k _ ↦ hinc k
    _ = σ2 * n := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-! ### Orthogonal martingales -/

/-- **Product of conditionally orthogonal martingales is a martingale.**
If `M`, `N` are martingales whose increments are conditionally orthogonal,
`μ[ΔM (i+1) · ΔN (i+1) | ℱ i] = 0`, then `M · N` is a martingale. The integrability of the
products `M i * N j` is taken as a hypothesis. -/
lemma martingale_mul [IsFiniteMeasure μ] {N : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hMN : ∀ i j, Integrable (M i * N j) μ)
    (hortho : ∀ i, μ[(M (i + 1) - M i) * (N (i + 1) - N i) | ℱ i] =ᵐ[μ] 0) :
    Martingale (fun n ↦ M n * N n) ℱ μ := by
  -- `hB`, `hC`, `hD` are algebraic consequences of `hMN`: expand each product.
  have hB : ∀ i, Integrable (M i * (N (i + 1) - N i)) μ := fun i ↦
    ((hMN i (i + 1)).sub (hMN i i)).congr
      (by filter_upwards with ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hC : ∀ i, Integrable (N i * (M (i + 1) - M i)) μ := fun i ↦
    (((hMN (i + 1) i).sub (hMN i i)).congr
      (by filter_upwards with ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring))
  have hD : ∀ i, Integrable ((M (i + 1) - M i) * (N (i + 1) - N i)) μ := fun i ↦
    ((((hMN (i + 1) (i + 1)).sub (hMN (i + 1) i)).sub
      ((hMN i (i + 1)).sub (hMN i i)))).congr
      (by filter_upwards with ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hMN : ∀ n, Integrable (M n * N n) μ := fun n ↦ hMN n n
  refine martingale_nat
    (fun n ↦ (hM.stronglyMeasurable n).mul (hN.stronglyMeasurable n)) hMN (fun i ↦ ?_)
  -- Increments of `M` and `N` have vanishing conditional expectation.
  have hcdM : μ[M (i + 1) - M i | ℱ i] =ᵐ[μ] 0 := hM.condExp_sub_ae_eq_zero (Nat.le_succ i)
  have hcdN : μ[N (i + 1) - N i | ℱ i] =ᵐ[μ] 0 := hN.condExp_sub_ae_eq_zero (Nat.le_succ i)
  -- Conditional expectations of the four pieces of the product increment.
  have eA : μ[M i * N i | ℱ i] = M i * N i :=
    condExp_of_stronglyMeasurable (ℱ.le i)
      ((hM.stronglyMeasurable i).mul (hN.stronglyMeasurable i)) (hMN i)
  have eB : μ[M i * (N (i + 1) - N i) | ℱ i] =ᵐ[μ] 0 := by
    have hpull : μ[M i * (N (i + 1) - N i) | ℱ i] =ᵐ[μ] M i * μ[N (i + 1) - N i | ℱ i] :=
      condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable i) (hB i)
        ((hN.integrable (i + 1)).sub (hN.integrable i))
    filter_upwards [hpull, hcdN] with ω ep ec
    have hz : μ[N (i + 1) - N i | ℱ i] ω = 0 := by simpa using ec
    simp only [ep, Pi.mul_apply, hz, mul_zero, Pi.zero_apply]
  have eC : μ[N i * (M (i + 1) - M i) | ℱ i] =ᵐ[μ] 0 := by
    have hpull : μ[N i * (M (i + 1) - M i) | ℱ i] =ᵐ[μ] N i * μ[M (i + 1) - M i | ℱ i] :=
      condExp_mul_of_stronglyMeasurable_left (hN.stronglyMeasurable i) (hC i)
        ((hM.integrable (i + 1)).sub (hM.integrable i))
    filter_upwards [hpull, hcdM] with ω ep ec
    have hz : μ[M (i + 1) - M i | ℱ i] ω = 0 := by simpa using ec
    simp only [ep, Pi.mul_apply, hz, mul_zero, Pi.zero_apply]
  -- Pointwise decomposition of the product increment.
  have hdecomp : M (i + 1) * N (i + 1)
      = M i * N i + M i * (N (i + 1) - N i) + N i * (M (i + 1) - M i)
        + (M (i + 1) - M i) * (N (i + 1) - N i) := by
    funext ω
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have hAB : Integrable (M i * N i + M i * (N (i + 1) - N i)) μ := (hMN i).add (hB i)
  have hABC : Integrable
      (M i * N i + M i * (N (i + 1) - N i) + N i * (M (i + 1) - M i)) μ := hAB.add (hC i)
  refine Filter.EventuallyEq.symm ?_
  rw [hdecomp]
  filter_upwards [condExp_add hABC (hD i) (ℱ i), condExp_add hAB (hC i) (ℱ i),
    condExp_add (hMN i) (hB i) (ℱ i), eB, eC, hortho i] with ω h1 h2 h3 hb hc hd
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 hb hc hd
  rw [h1, h2, h3, congrFun eA ω, hb, hc, hd]
  ring

/-- **Additivity of the quadratic variation for orthogonal martingales.**
If `M · N` is a martingale (e.g. `M`, `N` are conditionally orthogonal martingales, see
`martingale_mul`), then `⟨M + N⟩ = ⟨M⟩ + ⟨N⟩` a.e. This is predictable-part linearity together
with the fact that the predictable part of the martingale `M · N` vanishes. -/
lemma predQuadVar_add_of_martingale_mul {N : ℕ → Ω → ℝ}
    (hM2 : ∀ n, MemLp (M n) 2 μ) (hN2 : ∀ n, MemLp (N n) 2 μ)
    (hmart : Martingale (fun n ↦ M n * N n) ℱ μ) (n : ℕ) :
    predQuadVar (fun k ↦ M k + N k) ℱ μ n =ᵐ[μ] predQuadVar M ℱ μ n + predQuadVar N ℱ μ n := by
  have hproc : (fun k ↦ (M k + N k) ^ 2)
      = (M · ^ 2) + (N · ^ 2) + (2 : ℝ) • (fun k ↦ M k * N k) := by
    ext; simp; ring
  have hMint : ∀ k, Integrable ((M · ^ 2) k) μ := fun k ↦ (hM2 k).integrable_sq
  have hNint : ∀ k, Integrable ((N · ^ 2) k) μ := fun k ↦ (hN2 k).integrable_sq
  have hMNint : ∀ k, Integrable (((2 : ℝ) • fun k ↦ M k * N k) k) μ := fun k ↦ by
    simpa using ((hM2 k).integrable_mul (hN2 k)).smul (2 : ℝ)
  -- Split `⟨M+N⟩` by linearity of the predictable part.
  have h1 : predQuadVar (fun k ↦ M k + N k) ℱ μ n
      =ᵐ[μ] predictablePart ((M · ^ 2) + fun k ↦ N k ^ 2) ℱ μ n
        + predictablePart ((2 : ℝ) • fun k ↦ M k * N k) ℱ μ n := by
    rw [predQuadVar, hproc]
    exact predictablePart_add (fun k ↦ (hMint k).add (hNint k)) hMNint n
  have h2 : predictablePart ((M · ^ 2) + fun k ↦ N k ^ 2) ℱ μ n
      =ᵐ[μ] predQuadVar M ℱ μ n + predQuadVar N ℱ μ n := by
    simpa only [predQuadVar] using predictablePart_add hMint hNint n
  have h3 : predictablePart ((2 : ℝ) • fun k ↦ M k * N k) ℱ μ n =ᵐ[μ] 0 := by
    have hs := predictablePart_smul (ℱ := ℱ) (μ := μ) (f := fun k ↦ M k * N k) (2 : ℝ) n
    have hz := hmart.predictablePart_eq_zero n
    filter_upwards [hs, hz] with ω es ez
    simp only [Pi.smul_apply, Pi.zero_apply] at es ez ⊢
    rw [es, ez, smul_zero]
  filter_upwards [h1, h2, h3] with ω a1 a2 a3
  simp only [Pi.add_apply, Pi.zero_apply] at a1 a2 a3 ⊢
  rw [a1, a2, a3, add_zero]

end AlphaRAR

end

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


/-!
# Convergence in distribution: complements to Mathlib

Small additions to Mathlib's `TendstoInDistribution` API, used by the central limit theorems of
this project. All limits in the project are stated as
`TendstoInDistribution X atTop id (fun _ ↦ P) ν` with `ν` the limit law (a Gaussian): the identity
on `(E, ν)` is a random variable with law `ν`.

* `TendstoInDistribution.congr'`: change the sequence eventually (a.e. at each index) and the
  limit a.e.; Mathlib's `TendstoInDistribution.congr` asks for the change at every index.
* `TendstoInDistribution.comp`: precompose with a subsequence, or any map tending to the filter.
* `tendstoInDistribution_id_iff`: convergence to a random variable `Z` is convergence to the
  identity on the law of `Z`. This is how a limit named by a variable (Mathlib's
  `HasLaw Y (gaussianReal 0 σ²) P'`) and a limit named by its law are exchanged.
* `TendstoInDistribution.mul_of_tendstoInMeasure_const`: Slutsky for a product, the multiplicative
  twin of Mathlib's `TendstoInDistribution.add_of_tendstoInMeasure_const`.
-/

section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace AlphaRAR

variable {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mE : MeasurableSpace E} [TopologicalSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} {μ : ι → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- **Congruence for convergence in distribution**, with the sequence changed only eventually:
if `X i = Y i` a.e. for all large `i`, `Z = T` a.e., and every `Y i` is a.e.-measurable, then
`X i → Z` in distribution gives `Y i → T` in distribution. Mathlib's `TendstoInDistribution.congr`
asks for `X i = Y i` at every index. -/
lemma _root_.MeasureTheory.TendstoInDistribution.congr' {X Y : ι → Ω → E} {Z T : Ω' → E}
    (hXY : ∀ᶠ i in l, X i =ᵐ[μ i] Y i) (hZT : Z =ᵐ[μ'] T) (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (h : TendstoInDistribution X l Z μ μ') : TendstoInDistribution Y l T μ μ' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit.congr hZT
  tendsto := by
    have ht := h.tendsto
    rw [show (⟨μ'.map Z, inferInstance⟩ :
          ProbabilityMeasure E)
        = ⟨μ'.map T, inferInstance⟩ from
        Subtype.ext (Measure.map_congr hZT)] at ht
    refine ht.congr' ?_
    filter_upwards [hXY] with i hi
    exact Subtype.ext (Measure.map_congr hi)

/-- **Convergence in distribution along a subsequence**: precomposing with any `c` tending to the
filter (a subsequence, for `atTop`) preserves convergence in distribution. -/
lemma _root_.MeasureTheory.TendstoInDistribution.comp {X : ι → Ω → E} {Z : Ω' → E}
    {κ : Type*} {v : Filter κ} {c : κ → ι}
    (h : TendstoInDistribution X l Z μ μ') (hc : Tendsto c v l) :
    TendstoInDistribution (fun k ↦ X (c k)) v Z (fun k ↦ μ (c k)) μ' where
  forall_aemeasurable k := h.forall_aemeasurable (c k)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hc

/-- **A limit can be named by a variable or by its law**: `X i → Z` in distribution exactly when
`X i → id` in distribution on the law `ν` of `Z`. -/
lemma tendstoInDistribution_id_iff {X : ι → Ω → E} {Z : Ω' → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (hZ : HasLaw Z ν μ') :
    TendstoInDistribution X l id μ ν ↔ TendstoInDistribution X l Z μ μ' := by
  have hlim : (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure E)
      = ⟨μ'.map Z, inferInstance⟩ :=
    Subtype.ext (show ν.map id = μ'.map Z by rw [Measure.map_id, hZ.map_eq])
  constructor
  · intro h
    refine ⟨h.forall_aemeasurable, hZ.aemeasurable, ?_⟩
    have ht := h.tendsto
    rwa [hlim] at ht
  · intro h
    refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
    have ht := h.tendsto
    rwa [← hlim] at ht

/-- **Slutsky's theorem for a product**: if `X n → Z` in distribution and `Y n → c` in
probability, then `X n * Y n → Z * c` in distribution. The multiplicative twin of Mathlib's
`TendstoInDistribution.add_of_tendstoInMeasure_const`. -/
lemma _root_.MeasureTheory.TendstoInDistribution.mul_of_tendstoInMeasure_const
    {Ω'' : Type*} {mΩ'' : MeasurableSpace Ω''} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    [l.IsCountablyGenerated] {X Y : ι → Ω'' → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ'') μ')
    (hY_tendsto : TendstoInMeasure μ'' Y l (fun _ ↦ c)) (hY : ∀ i, AEMeasurable (Y i) μ'') :
    TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) l (fun ω ↦ Z ω * c) (fun _ ↦ μ'') μ' :=
  hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (by fun_prop) hY_tendsto hY

end AlphaRAR

end

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


/-!
# Analytic ingredients of the martingale central limit theorem

Bounds on the complex and real exponentials, conditional characteristic increments, and bounded
convergence in probability: the analytic ingredients of the martingale central limit theorem of
`MartingaleCLT.lean`, stated for their own sake.

## Main results

* `AlphaRAR.norm_expI_sub_taylor_le` : `‖e^{ix} - (1 + ix - x²/2)‖ ≤ min (2x²) |x|³`,
  the second-order expansion of the complex exponential on the imaginary axis, valid for every
  real `x` (Mathlib's `Complex.norm_exp_sub_one_sub_id_le` needs `‖x‖ ≤ 1`).
* `AlphaRAR.abs_exp_mul_one_sub_le'` : `|eʸ(1-y) - 1| ≤ y² eʸ` for `y ≥ 0`.
* `AlphaRAR.tendsto_integral_of_tendstoInMeasure` : bounded convergence in probability,
  `∫ g n → ∫ f` when `g n → f` in measure and `‖g n‖ ≤ C` a.e.
* `AlphaRAR.tendsto_integral_sq_indicator_gt` : `∫ Z² 𝟙{|Z| > c} → 0` as `c → ∞` for `Z ∈ L²`, the
  analytic heart of every i.i.d. Lindeberg condition.
-/

section

open Complex intervalIntegral MeasureTheory
open scoped ENNReal ProbabilityTheory Real Topology

namespace AlphaRAR

section ExpBound

/-- Derivative of `s ↦ (s : ℂ)`. -/
lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

/-- Derivative of `s ↦ (s : ℂ) * I`. -/
lemma hasDerivAt_ofReal_mul_I (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I x := by
  simpa using (hasDerivAt_ofReal x).mul_const I

/-- Derivative of `s ↦ exp (s * I)` as a map `ℝ → ℂ`. -/
lemma hasDerivAt_expI (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (s * I)) (Complex.exp (x * I) * I) x :=
  (hasDerivAt_ofReal_mul_I x).cexp

/-- Derivative of `s ↦ (s : ℂ)² / 2`. -/
lemma hasDerivAt_ofReal_sq_div_two (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 / 2) (x : ℂ) x := by
  have hr : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
    have h : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
      simpa [pow_one] using hasDerivAt_pow 2 x
    have hd := h.div_const 2
    rw [show (2 * x) / 2 = x by ring] at hd
    exact hd
  simpa [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using hr.ofReal_comp

/-- On the segment between `0` and `x`, points have absolute value `≤ |x|`. -/
lemma abs_le_of_mem_uIoc {x s : ℝ} (hs : s ∈ Set.uIoc 0 x) : |s| ≤ |x| := by
  simp only [Set.uIoc, Set.mem_Ioc] at hs
  obtain ⟨h1, h2⟩ := hs
  have hmin : -|x| ≤ (0 ⊓ x) := le_min (neg_nonpos.mpr (abs_nonneg x)) (neg_abs_le x)
  have hmax : (0 ⊔ x) ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- First-order bound: `‖e^{ix} - 1‖ ≤ |x|`. -/
lemma norm_expI_sub_one_le (x : ℝ) : ‖Complex.exp (x * I) - 1‖ ≤ |x| := by
  have key : Complex.exp (x * I) - 1 = ∫ s in (0 : ℝ)..x, Complex.exp (s * I) * I := by
    have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
      (f := fun s : ℝ ↦ Complex.exp (s * I))
      (f' := fun s : ℝ ↦ Complex.exp (s * I) * I)
      (fun s _ ↦ hasDerivAt_expI s)
      (by apply Continuous.intervalIntegrable; fun_prop)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h.symm
  rw [key]
  calc ‖∫ s in (0 : ℝ)..x, Complex.exp (s * I) * I‖
      ≤ 1 * |x - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s _
        simp [Complex.norm_exp_ofReal_mul_I]
    _ = |x| := by rw [one_mul, sub_zero]

/-- Second-order bound: `‖e^{ix} - 1 - ix‖ ≤ x²`. -/
lemma norm_expI_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (x * I) - 1 - x * I‖ ≤ x ^ 2 := by
  have key : Complex.exp (x * I) - 1 - x * I
      = ∫ s in (0 : ℝ)..x, (Complex.exp (s * I) * I - I) := by
    have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
      (f := fun s : ℝ ↦ Complex.exp (s * I) - 1 - s * I)
      (f' := fun s : ℝ ↦ Complex.exp (s * I) * I - I)
      (fun s _ ↦ ((hasDerivAt_expI s).sub_const 1).sub (hasDerivAt_ofReal_mul_I s))
      (by apply Continuous.intervalIntegrable; fun_prop)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at h
    exact h.symm
  rw [key]
  calc ‖∫ s in (0 : ℝ)..x, (Complex.exp (s * I) * I - I)‖
      ≤ |x| * |x - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        have heq : Complex.exp (s * I) * I - I = (Complex.exp (s * I) - 1) * I := by ring
        rw [heq, norm_mul, Complex.norm_I, mul_one]
        exact le_trans (norm_expI_sub_one_le s) (abs_le_of_mem_uIoc hs)
    _ = x ^ 2 := by rw [sub_zero, ← sq_abs x, pow_two]

/-- **Complex exponential expansion**: the second-order Taylor remainder of `e^{ix}` on the
imaginary axis is `O(min(x², |x|³))`. -/
lemma norm_expI_sub_taylor_le (x : ℝ) :
    ‖Complex.exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ min (2 * x ^ 2) (|x| ^ 3) := by
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · -- quadratic bound `2 x²` via the triangle inequality
    have h2 : ‖(x : ℂ) ^ 2 / 2‖ = x ^ 2 / 2 := by
      have hcast : ((x : ℂ) ^ 2 / 2) = ((x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖Complex.exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖
        ≤ ‖Complex.exp (x * I) - 1 - x * I‖ + ‖(x : ℂ) ^ 2 / 2‖ := norm_add_le _ _
      _ ≤ x ^ 2 + x ^ 2 / 2 := by rw [h2]; linarith [norm_expI_sub_one_sub_le x]
      _ ≤ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
  · -- cubic bound `|x|³` via a third integration
    have key : Complex.exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2
        = ∫ s in (0 : ℝ)..x, (Complex.exp (s * I) * I - I + s) := by
      have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
        (f := fun s : ℝ ↦ Complex.exp (s * I) - 1 - s * I + (s : ℂ) ^ 2 / 2)
        (f' := fun s : ℝ ↦ Complex.exp (s * I) * I - I + s)
        (fun s _ ↦ (((hasDerivAt_expI s).sub_const 1).sub (hasDerivAt_ofReal_mul_I s)).add
          (hasDerivAt_ofReal_sq_div_two s))
        (by apply Continuous.intervalIntegrable; fun_prop)
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero] at h
      exact h.symm
    rw [key]
    calc ‖∫ s in (0 : ℝ)..x, (Complex.exp (s * I) * I - I + s)‖
        ≤ x ^ 2 * |x - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          have heq : Complex.exp (s * I) * I - I + (s : ℂ)
              = (Complex.exp (s * I) - 1 - s * I) * I := by
            rw [sub_mul, sub_mul, one_mul, mul_assoc, Complex.I_mul_I]; ring
          rw [heq, norm_mul, Complex.norm_I, mul_one]
          refine le_trans (norm_expI_sub_one_sub_le s) ?_
          nlinarith [abs_le_of_mem_uIoc hs, abs_nonneg s, abs_nonneg x, sq_abs s, sq_abs x]
      _ = |x| ^ 3 := by rw [sub_zero, ← sq_abs x]; ring

end ExpBound

section RealExpBound

/-- **Real elementary bound**: `|eʸ(1-y) - 1| ≤ y²·eʸ` for every `y ≥ 0`. The factor `eʸ` is what
makes it valid past `y = 1`; on `[0, 1]` the bound `y²` would do, but the predictable variation the
bound is applied to is only known to be bounded, not `≤ 1`. -/
lemma abs_exp_mul_one_sub_le' {y : ℝ} (hy : 0 ≤ y) :
    |Real.exp y * (1 - y) - 1| ≤ y ^ 2 * Real.exp y := by
  have hle : Real.exp y * (1 - y) ≤ 1 := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have hquad : (0 : ℝ) ≤ 1 - y + y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hge : 1 ≤ Real.exp y * (1 - y) + y ^ 2 * Real.exp y := by
    have hexp : (1 : ℝ) + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    nlinarith [mul_le_mul_of_nonneg_right hexp hquad, pow_nonneg hy 3, Real.exp_pos y]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **`exp(-·)` is `1`-Lipschitz on `[0,∞)`**: for `a, b ≥ 0`, `|e^{-a} - e^{-b}| ≤ |a - b|`.
Used to transfer `V_n → σ²` in probability through the map `x ↦ e^{-(t²/2)x}`. -/
lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]
    exact this hb ha (not_le.mp hab).le
  have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -a + -(b - a) = -b from by ring]
  have hle1 : Real.exp (-a) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hub : 1 - Real.exp (-(b - a)) ≤ b - a := by
    have := Real.add_one_le_exp (-(b - a)); linarith
  have h2 : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    rw [hfac]
    calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
        ≤ 1 * (1 - Real.exp (-(b - a))) := mul_le_mul_of_nonneg_right hle1 hpos
      _ = 1 - Real.exp (-(b - a)) := one_mul _
      _ ≤ b - a := hub
  have h3 : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  rw [abs_of_nonneg h3, abs_of_nonpos (by linarith : a - b ≤ 0)]
  linarith [h2]

/-- **Factor bound behind the one-step `Z`-increment estimate.** For `v ≥ 0` and a complex `w`
approximating `1 - (t²/2)v` with error `‖w - (1 - (t²/2)v)‖ ≤ ρ`, the multiplicative increment
`e^{(t²/2)v} w - 1` has modulus
`‖e^{(t²/2)v} w - 1‖ ≤ e^{(t²/2)v}·((t⁴/4)v² + ρ)`.
Split `e^{y}w - 1 = e^{y}(w-(1-y)) + (e^{y}(1-y)-1)` with `y = (t²/2)v`; the first term is
bounded by `e^{y}ρ`, the second by `y²e^{y}` via `abs_exp_mul_one_sub_le'`. The `e^{y}` factor is
essential — `y` is only known to be bounded, not `≤ 1`. -/
lemma norm_expVar_mul_sub_one_le {t v ρ : ℝ} (hv : 0 ≤ v) {w : ℂ}
    (hw : ‖w - (1 - ((t ^ 2 / 2 * v : ℝ) : ℂ))‖ ≤ ρ) :
    ‖Complex.exp ((t ^ 2 / 2 * v : ℝ) : ℂ) * w - 1‖
      ≤ Real.exp (t ^ 2 / 2 * v) * (t ^ 4 / 4 * v ^ 2 + ρ) := by
  set y : ℝ := t ^ 2 / 2 * v with hy
  have hy_nn : 0 ≤ y := by rw [hy]; exact mul_nonneg (by positivity) hv
  have hnorm_expy : ‖Complex.exp (y : ℂ)‖ = Real.exp y := by
    rw [Complex.norm_exp, Complex.ofReal_re]
  have he : ((Real.exp y * (1 - y) - 1 : ℝ) : ℂ) = Complex.exp (y : ℂ) * (1 - (y : ℂ)) - 1 := by
    push_cast; ring
  have hbound2 : ‖Complex.exp (y : ℂ) * (1 - (y : ℂ)) - 1‖ ≤ y ^ 2 * Real.exp y := by
    rw [← he, Complex.norm_real, Real.norm_eq_abs]
    exact abs_exp_mul_one_sub_le' hy_nn
  have hsplit : Complex.exp (y : ℂ) * w - 1
      = Complex.exp (y : ℂ) * (w - (1 - (y : ℂ))) + (Complex.exp (y : ℂ) * (1 - (y : ℂ)) - 1) := by
    ring
  calc ‖Complex.exp (y : ℂ) * w - 1‖
      = ‖Complex.exp (y : ℂ) * (w - (1 - (y : ℂ)))
          + (Complex.exp (y : ℂ) * (1 - (y : ℂ)) - 1)‖ := by rw [hsplit]
    _ ≤ ‖Complex.exp (y : ℂ) * (w - (1 - (y : ℂ)))‖
          + ‖Complex.exp (y : ℂ) * (1 - (y : ℂ)) - 1‖ := norm_add_le _ _
    _ = Real.exp y * ‖w - (1 - (y : ℂ))‖ + ‖Complex.exp (y : ℂ) * (1 - (y : ℂ)) - 1‖ := by
        rw [norm_mul, hnorm_expy]
    _ ≤ Real.exp y * ρ + y ^ 2 * Real.exp y :=
        add_le_add (mul_le_mul_of_nonneg_left hw (Real.exp_pos y).le) hbound2
    _ = Real.exp y * (t ^ 4 / 4 * v ^ 2 + ρ) := by rw [hy]; ring

end RealExpBound

section CondChar

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- **Conditional characteristic increment**: for a centered square-integrable increment `Δ` and a
sub-σ-algebra `m`, the conditional characteristic function `E[e^{itΔ}|m]` agrees with
`1 - (t²/2)E[Δ²|m]` up to an error whose norm is bounded a.e. by the conditional expectation of
`min(2t²Δ², |t|³|Δ|³)`. -/
lemma norm_condExp_expI_sub_le [IsProbabilityMeasure P] (hm : m ≤ m0)
    {Δ : Ω → ℝ} (hΔ : MemLp Δ 2 P) (hcent : P[Δ | m] =ᵐ[P] 0) (t : ℝ) :
    (fun ω ↦ ‖(P[fun ω' ↦ Complex.exp (((t * Δ ω' : ℝ) : ℂ) * I) | m]) ω
        - (1 - (((t ^ 2 / 2) * (P[fun ω' ↦ (Δ ω') ^ 2 | m]) ω : ℝ) : ℂ))‖)
      ≤ᵐ[P] P[fun ω' ↦ min (2 * t ^ 2 * (Δ ω') ^ 2) (|t| ^ 3 * |Δ ω'| ^ 3) | m] := by
  classical
  have hΔ1 : Integrable Δ P := hΔ.integrable one_le_two
  have hΔ2 : Integrable (fun ω ↦ (Δ ω) ^ 2) P := hΔ.integrable_sq
  have haesm : AEStronglyMeasurable Δ P := hΔ.aestronglyMeasurable
  -- integrand functions
  set g : Ω → ℂ := fun ω' ↦ Complex.exp (((t * Δ ω' : ℝ) : ℂ) * I) with hg_def
  set lin : Ω → ℂ := fun ω' ↦ ((t * Δ ω' : ℝ) : ℂ) * I with hlin_def
  set quad : Ω → ℂ := fun ω' ↦ (((t * Δ ω' : ℝ) : ℂ)) ^ 2 / 2 with hquad_def
  let R : Ω → ℂ := fun ω' ↦ g ω' - 1 - lin ω' + quad ω'
  let v : Ω → ℝ := P[fun ω' ↦ (Δ ω') ^ 2 | m]
  let φ : Ω → ℝ := fun ω' ↦ min (2 * t ^ 2 * (Δ ω') ^ 2) (|t| ^ 3 * |Δ ω'| ^ 3)
  -- helper: condExp commutes with the coercion ℝ → ℂ
  have hofReal : ∀ (f : Ω → ℝ), Integrable f P →
      (P[fun ω ↦ ((f ω : ℝ) : ℂ) | m]) =ᵐ[P] fun ω ↦ ((P[f | m] ω : ℝ) : ℂ) :=
    fun f hf ↦ (Complex.ofRealCLM.comp_condExp_comm hf).symm
  -- integrabilities
  have hg_aesm : AEStronglyMeasurable g P :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (haesm.const_mul t)).mul aestronglyMeasurable_const)
  have hg_int : Integrable g P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg_aesm (ae_of_all _ fun ω ↦ ?_)
    simp only [hg_def]
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I (t * Δ ω))
  have hlin_int : Integrable lin P :=
    (Complex.ofRealCLM.integrable_comp (hΔ1.const_mul t)).mul_const I
  have hquad_eq : quad = fun ω ↦ ((t ^ 2 / 2 * (Δ ω) ^ 2 : ℝ) : ℂ) := by
    funext ω; simp only [hquad_def]; push_cast; ring
  have hquad_int : Integrable quad P := by
    rw [hquad_eq]
    exact Complex.ofRealCLM.integrable_comp (hΔ2.const_mul (t ^ 2 / 2))
  have hR_int : Integrable R P := ((hg_int.sub (integrable_const 1)).sub hlin_int).add hquad_int
  -- pointwise bound on the remainder R
  have hR_le : ∀ ω, ‖R ω‖ ≤ φ ω := fun ω ↦ by
    have h := norm_expI_sub_taylor_le (t * Δ ω)
    have e1 : (2 : ℝ) * (t * Δ ω) ^ 2 = 2 * t ^ 2 * (Δ ω) ^ 2 := by ring
    have e2 : |t * Δ ω| ^ 3 = |t| ^ 3 * |Δ ω| ^ 3 := by rw [abs_mul, mul_pow]
    rw [e1, e2] at h
    exact h
  -- helper: pull a real scalar out of a real conditional expectation
  have hcond_smul : ∀ (c : ℝ) (f : Ω → ℝ),
      P[fun ω ↦ c * f ω | m] =ᵐ[P] fun ω ↦ c * P[f | m] ω := by
    intro c f
    have hcf : (fun ω ↦ c * f ω) = c • f := by funext ω; simp [Pi.smul_apply]
    rw [hcf]
    filter_upwards [condExp_smul c f m] with ω hω
    rw [hω]; simp [Pi.smul_apply]
  -- condExp of the three easy pieces
  have hc1 : P[fun _ : Ω ↦ (1 : ℂ) | m] = fun _ ↦ 1 := condExp_const hm 1
  have hclin : P[lin | m] =ᵐ[P] 0 := by
    have hI : lin = fun ω ↦ (↑t * I) • ((Δ ω : ℝ) : ℂ) := by
      funext ω; simp only [hlin_def, smul_eq_mul]; push_cast; ring
    rw [hI]
    have hz : P[fun ω ↦ ((Δ ω : ℝ) : ℂ) | m] =ᵐ[P] 0 := by
      filter_upwards [hofReal Δ hΔ1, hcent] with ω hω hω0
      rw [hω, hω0]; simp
    calc P[fun ω ↦ ((t : ℂ) * I) • ((Δ ω : ℝ) : ℂ) | m]
        =ᵐ[P] ((t : ℂ) * I) • P[fun ω ↦ ((Δ ω : ℝ) : ℂ) | m] :=
          condExp_smul ((t : ℂ) * I) (fun ω ↦ ((Δ ω : ℝ) : ℂ)) m
      _ =ᵐ[P] 0 := by filter_upwards [hz] with ω hω; rw [Pi.smul_apply, hω]; simp
  have hcquad : P[quad | m] =ᵐ[P] fun ω ↦ ((t ^ 2 / 2 * v ω : ℝ) : ℂ) := by
    rw [hquad_eq]
    calc P[fun ω ↦ ((t ^ 2 / 2 * (Δ ω) ^ 2 : ℝ) : ℂ) | m]
        =ᵐ[P] fun ω ↦ ((P[fun ω' ↦ t ^ 2 / 2 * (Δ ω') ^ 2 | m] ω : ℝ) : ℂ) :=
          hofReal _ (hΔ2.const_mul (t ^ 2 / 2))
      _ =ᵐ[P] fun ω ↦ ((t ^ 2 / 2 * v ω : ℝ) : ℂ) := by
          filter_upwards [hcond_smul (t ^ 2 / 2) (fun ω ↦ (Δ ω) ^ 2)] with ω hω
          rw [hω]
  -- the key identity: `E[g|m] - (1 - ↑(t²/2·v)) =ᵐ E[R|m]`
  have hgR : (fun ω ↦ (P[g | m]) ω - (1 - ((t ^ 2 / 2 * v ω : ℝ) : ℂ))) =ᵐ[P] P[R | m] := by
    have hRexp : P[R | m] =ᵐ[P]
        fun ω ↦ (P[g | m]) ω - 1 - (P[lin | m]) ω + (P[quad | m]) ω := by
      have hR_eq : R = g - (fun _ ↦ 1) - lin + quad := rfl
      rw [hR_eq]
      filter_upwards
        [condExp_add ((hg_int.sub (integrable_const 1)).sub hlin_int) hquad_int m,
          condExp_sub (hg_int.sub (integrable_const 1)) hlin_int m,
          condExp_sub hg_int (integrable_const 1) m] with ω hadd hsub1 hsub2
      simp only [Pi.add_apply, Pi.sub_apply, hc1] at hadd hsub1 hsub2 ⊢
      rw [hadd, hsub1, hsub2]
    filter_upwards [hRexp, hclin, hcquad] with ω hR hlin0 hquad0
    rw [hR]
    simp only [Pi.zero_apply] at hlin0
    rw [hlin0, hquad0]; ring
  -- assemble the norm bound
  have hφ_aesm : AEStronglyMeasurable φ P := by
    have hcont : Continuous (fun x : ℝ ↦ min (2 * t ^ 2 * x ^ 2) (|t| ^ 3 * |x| ^ 3)) := by
      fun_prop
    exact hcont.comp_aestronglyMeasurable haesm
  have hφ_nonneg : ∀ ω, 0 ≤ φ ω := fun ω ↦ le_min (by positivity) (by positivity)
  have hφ_int : Integrable φ P :=
    (hΔ2.const_mul (2 * t ^ 2)).mono' hφ_aesm
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg ω)]; exact min_le_left _ _)
  have hnorm : (fun ω ↦ ‖(P[R | m]) ω‖) ≤ᵐ[P] P[fun ω ↦ ‖R ω‖ | m] := norm_condExp_le R
  have hmono : P[fun ω ↦ ‖R ω‖ | m] ≤ᵐ[P] P[φ | m] :=
    condExp_mono hR_int.norm hφ_int (ae_of_all _ hR_le)
  filter_upwards [hgR, hnorm, hmono] with ω h1 h2 h3
  rw [h1]
  exact le_trans h2 h3

/-- Conditional variance split at level `ε` (per-cell core):
`E[d²|m] ≤ ε² + E[d²·𝟙{|d|>ε}|m]` a.e. -/
lemma condExp_sq_le [IsProbabilityMeasure P] {d : Ω → ℝ} (hd : Measurable d)
    (hd2 : MemLp d 2 P) (hm : m ≤ m0) (ε : ℝ) :
    P[fun ω ↦ (d ω) ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ ε ^ 2 + (P[{ω | ε < |d ω|}.indicator (fun ω ↦ (d ω) ^ 2) | m]) ω := by
  set s : Set Ω := {ω | ε < |d ω|} with hs_def
  have hs : MeasurableSet s := measurableSet_lt measurable_const hd.abs
  have hind_int : Integrable (s.indicator (fun ω ↦ (d ω) ^ 2)) P :=
    hd2.integrable_sq.indicator hs
  have hle : ((fun ω ↦ (d ω) ^ 2) - s.indicator (fun ω ↦ (d ω) ^ 2)) ≤ᵐ[P] fun _ ↦ ε ^ 2 := by
    filter_upwards with ω
    simp only [Pi.sub_apply]
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h, sub_self]; exact sq_nonneg ε
    · rw [Set.indicator_of_notMem h, sub_zero]
      have hd_le : |d ω| ≤ ε := by simpa only [hs_def, Set.mem_ofPred_eq, not_lt] using h
      nlinarith [sq_abs (d ω), abs_nonneg (d ω), hd_le]
  have hsub : P[(fun ω ↦ (d ω) ^ 2) - s.indicator (fun ω ↦ (d ω) ^ 2) | m]
      ≤ᵐ[P] fun _ ↦ ε ^ 2 := by
    rw [← condExp_const (μ := P) hm (ε ^ 2)]
    exact condExp_mono (hd2.integrable_sq.sub hind_int) (integrable_const _) hle
  filter_upwards [condExp_sub hd2.integrable_sq hind_int m, hsub] with ω hsplit hb
  rw [hsplit] at hb
  simp only [Pi.sub_apply] at hb
  linarith

/-- Pull a real scalar out of a real conditional expectation. -/
lemma condExp_const_mul (c : ℝ) (f : Ω → ℝ) :
    P[fun ω ↦ c * f ω | m] =ᵐ[P] fun ω ↦ c * (P[f | m]) ω := condExp_smul c f m

/-- Split the conditional expectation of `min(2t²d², |t|³|d|³)` at level `ε ≥ 0` into a
`v`-term and a Lindeberg term (per-cell core). -/
lemma condExp_min_le {d : Ω → ℝ} (hd : Measurable d)
    (hd2 : MemLp d 2 P) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    P[fun ω ↦ min (2 * t ^ 2 * (d ω) ^ 2) (|t| ^ 3 * |d ω| ^ 3) | m] ≤ᵐ[P]
      fun ω ↦ |t| ^ 3 * ε * (P[fun ω ↦ (d ω) ^ 2 | m]) ω
        + 2 * t ^ 2 * (P[{ω | ε < |d ω|}.indicator (fun ω ↦ (d ω) ^ 2) | m]) ω := by
  set s : Set Ω := {ω | ε < |d ω|} with hs_def
  have hs : MeasurableSet s := measurableSet_lt measurable_const hd.abs
  have hind_int : Integrable (s.indicator (fun ω ↦ (d ω) ^ 2)) P :=
    hd2.integrable_sq.indicator hs
  have hmin_int :
      Integrable (fun ω ↦ min (2 * t ^ 2 * (d ω) ^ 2) (|t| ^ 3 * |d ω| ^ 3)) P := by
    have hcont : Continuous (fun x : ℝ ↦ min (2 * t ^ 2 * x ^ 2) (|t| ^ 3 * |x| ^ 3)) := by
      fun_prop
    refine (hd2.integrable_sq.const_mul (2 * t ^ 2)).mono'
      (hcont.comp_aestronglyMeasurable hd.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
    exact min_le_left _ _
  have hle : ∀ ω, min (2 * t ^ 2 * (d ω) ^ 2) (|t| ^ 3 * |d ω| ^ 3) ≤
      |t| ^ 3 * ε * (d ω) ^ 2 + 2 * t ^ 2 * (s.indicator (fun ω ↦ (d ω) ^ 2) ω) := by
    intro ω
    have hnn0 : 0 ≤ |t| ^ 3 * ε * (d ω) ^ 2 := by positivity
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h]
      have hml := min_le_left (2 * t ^ 2 * (d ω) ^ 2) (|t| ^ 3 * |d ω| ^ 3)
      linarith
    · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      have hd_le : |d ω| ≤ ε := by simpa only [hs_def, Set.mem_ofPred_eq, not_lt] using h
      have hmr := min_le_right (2 * t ^ 2 * (d ω) ^ 2) (|t| ^ 3 * |d ω| ^ 3)
      have hcube : |t| ^ 3 * |d ω| ^ 3 ≤ |t| ^ 3 * ε * (d ω) ^ 2 := by
        have h2 : |d ω| ^ 3 = |d ω| * (d ω) ^ 2 := by rw [pow_succ, sq_abs]; ring
        have hi : |d ω| ^ 3 ≤ ε * (d ω) ^ 2 := by
          rw [h2]; exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hi (pow_nonneg (abs_nonneg t) 3)
      linarith
  have hg_int := (hd2.integrable_sq.const_mul (|t| ^ 3 * ε)).add
    (hind_int.const_mul (2 * t ^ 2))
  have hmono := condExp_mono (m := m) hmin_int hg_int (ae_of_all _ hle)
  filter_upwards [hmono,
    condExp_add (hd2.integrable_sq.const_mul (|t| ^ 3 * ε)) (hind_int.const_mul (2 * t ^ 2)) m,
    condExp_const_mul (m := m) (|t| ^ 3 * ε) (fun ω ↦ (d ω) ^ 2),
    condExp_const_mul (m := m) (2 * t ^ 2) (s.indicator (fun ω ↦ (d ω) ^ 2))]
    with ω hm1 hadd h1 h2
  rw [hadd] at hm1
  simp only [Pi.add_apply] at hm1
  rw [h1, h2] at hm1
  exact hm1

end CondChar

section BoundedConvergence

open Filter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Bounded convergence in probability.** On a finite measure, if `g n → f` in measure and
`‖g n‖ ≤ C` a.e. uniformly in `n`, then `∫ g n → ∫ f`. Every subsequence has a further subsequence
converging a.e. (`TendstoInMeasure.exists_seq_tendsto_ae`), along which dominated convergence
applies. This is the quantitative core of the bounded-convergence steps of the martingale CLT
(`V_n →ᵖ σ²` and `L_n(ε) →ᵖ 0`). -/
lemma tendsto_integral_of_tendstoInMeasure [IsFiniteMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℕ → Ω → E} {f : Ω → E} {C : ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (g n) P) (hbdd : ∀ n, ∀ᵐ ω ∂P, ‖g n ω‖ ≤ C)
    (hconv : TendstoInMeasure P g atTop f) :
    Tendsto (fun n ↦ ∫ ω, g n ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, -, hae⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  exact ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun _ ↦ hmeas _)
    (integrable_const C) (fun _ ↦ hbdd _) hae⟩

/-- **Bounded × (→ 0 in measure) = → 0 in measure.** If `‖f n‖ ≤ C` a.e. and `h n → 0` in
measure, then `f n · h n → 0` in measure. -/
lemma tendstoInMeasure_bdd_mul {f h : ℕ → Ω → ℂ} {C : ℝ}
    (hf : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ C) (hh : TendstoInMeasure P h atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω * h n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  rw [tendstoInMeasure_iff_dist] at hh
  intro ε hε
  let C' := max C 1
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsub : ∀ n, {ω | ε ≤ dist (f n ω * h n ω) 0} ≤ᵐ[P] {ω | ε / C' ≤ dist (h n ω) 0} := by
    intro n
    filter_upwards [hf n] with ω hbd hmem
    have h1 : ε ≤ ‖f n ω‖ * ‖h n ω‖ := by
      have hd : ε ≤ dist (f n ω * h n ω) 0 := hmem
      rwa [dist_zero_right, norm_mul] at hd
    change ε / C' ≤ dist (h n ω) 0
    rw [dist_zero_right, div_le_iff₀ hC'0]
    calc ε ≤ ‖f n ω‖ * ‖h n ω‖ := h1
      _ ≤ C' * ‖h n ω‖ :=
          mul_le_mul_of_nonneg_right (le_trans hbd (le_max_left _ _)) (norm_nonneg _)
      _ = ‖h n ω‖ * C' := mul_comm _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh (ε / C') (by positivity))
    (fun _ ↦ zero_le) (fun n ↦ measure_mono_ae (hsub n))

/-- **Domination for convergence in measure.** If `0 ≤ g n ≤ h n` a.e. and `h n → 0` in measure,
then `g n → 0` in measure. -/
lemma tendstoInMeasure_zero_of_le {g h : ℕ → Ω → ℝ}
    (hg0 : ∀ n, (0 : Ω → ℝ) ≤ᵐ[P] g n) (hgh : ∀ n, g n ≤ᵐ[P] h n)
    (hh : TendstoInMeasure P h atTop 0) : TendstoInMeasure P g atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  rw [tendstoInMeasure_iff_dist] at hh
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ dist (g n ω) 0} ≤ᵐ[P] {ω | ε ≤ dist (h n ω) 0} := by
    intro n
    filter_upwards [hg0 n, hgh n] with ω h0 h1 hmem
    simp only [Pi.zero_apply] at h0
    have hg : ε ≤ dist (g n ω) 0 := hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hg
    change ε ≤ dist (h n ω) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans h0 h1)]
    exact le_trans hg h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh ε hε)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono_ae (hsub n))

/-- **Tail of a square-integrable variable vanishes.** If `Z²` is integrable, then
`∫ Z²·𝟙{|Z|>c} → 0` as `c → ∞`. This is the analytic heart of the i.i.d. Lindeberg condition:
each cell's conditional Lindeberg quantity is (a proportion times) `E[(ξ-θ)²𝟙{|ξ-θ|>c_n}]` with
`c_n → ∞`. -/
lemma tendsto_integral_sq_indicator_gt {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ2 : MemLp Z 2 P) :
    Tendsto (fun c : ℝ ↦ ∫ ω, {ω | c < |Z ω|}.indicator (fun ω ↦ (Z ω) ^ 2) ω ∂P)
      atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (Z ω) ^ 2)
    (Eventually.of_forall fun c ↦ (hZ2.integrable_sq.aestronglyMeasurable).indicator
      (measurableSet_lt measurable_const hZ.abs))
    (Eventually.of_forall fun c ↦ ae_of_all _ fun ω ↦ ?_) hZ2.integrable_sq
    (ae_of_all _ fun ω ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)]
    exact Set.indicator_le_self' (fun a _ ↦ sq_nonneg (Z a)) ω
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (|Z ω|)] with c hc
    exact Set.indicator_of_notMem (show ω ∉ {ω | c < |Z ω|} from not_lt.mpr hc.le) _

end BoundedConvergence

end AlphaRAR

end

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


/-!
# Martingale central limit theorem (Lindeberg form)

This file develops, for a triangular array of martingale differences, the
one-dimensional central limit theorem in Lindeberg form (the Hall–Heyde form).
The analytic top of the argument (Lévy's continuity theorem, the Gaussian
characteristic function, `TendstoInDistribution` and Slutsky) is already in
Mathlib; here we build the martingale core. The statement has the shape of Mathlib's i.i.d.
central limit theorem `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`: the row sums
converge in distribution to any random variable `Y` with `HasLaw Y (gaussianReal 0 σ²)`.

This file is library-shaped staging (cf. the `AlphaRAR/ForLMLExplore/` directory).

The analytic ingredients (bounds on the exponentials, conditional characteristic increments,
bounded convergence in probability) are in `MartingaleCLTIngredients.lean`.

## Main results

* `AlphaRAR.MartDiffArray` : a triangular array of martingale differences, carrying its row
  filtrations, square-integrability, the martingale-difference property and adaptedness.
* `AlphaRAR.MartDiffArray.mart_clt` : **the martingale CLT in Lindeberg form**. If the predictable
  variation `V_n` converges in probability to `σ²` and the conditional Lindeberg quantities
  `L_n(ε)` converge in probability to `0` for every `ε > 0`, then the row sums converge in
  distribution to `𝒩(0, σ²)`.
* `AlphaRAR.MartDiffArray.clt_charFun` : the characteristic-function form behind `mart_clt`,
  `𝔼[e^{it S_n}] → e^{-t²σ²/2}`, obtained from the bounded-predictable-variation case
  `clt_charFun_bounded` by truncation.
* `AlphaRAR.MartDiffArray.predVar_ae_eq_predQuadVar` : the array's predictable variation is the
  predictable quadratic variation `⟨S_{n,·}⟩_{k_n}` of the row martingale (`martingale_partialSum`).
* `AlphaRAR.MartDiffArray.ofSeq` : the array built from a single adapted sequence, with
  `rowSum_ofSeq` and `predVar_ofSeq` identifying its row sums and predictable variation.
* `AlphaRAR.MartDiffArray.condVar_ae_eq_condVar` : the array's conditional variance agrees a.e.
  with Mathlib's `ProbabilityTheory.condVar`.

The complements to Mathlib's `TendstoInDistribution` API that the applications use (eventual
congruence, subsequences, naming a limit by its law, Slutsky for a product, Cramér–Wold) are in
`AlphaRAR.ForLMLExplore.MeasureTheory.Function.TendstoInDistribution`, which this file imports
publicly.
-/

section

open Complex intervalIntegral MeasureTheory
open scoped ENNReal ProbabilityTheory Real Topology

namespace AlphaRAR

section Array

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A triangular array of square-integrable martingale differences, with one filtration per row:
row `n` carries its own filtration `𝓕 n` and increments `d n 0, …, d n (k n - 1)`, each `d n i`
measurable with respect to `𝓕 n (i+1)`, square integrable, and a martingale difference
`E[d n i | 𝓕 n i] = 0`. This is the data of the Lindeberg martingale central limit theorem.

Allowing the filtration to depend on the row `n` costs nothing: every step of the argument works
within a single row, and the cross-row limits (`V_n → σ²`, `L_n(ε) → 0` in probability) only refer
to the measure `P`. It is what lets the self-normalized/joint applications feed a different
filtration for each normalization. -/
structure MartDiffArray (P : Measure Ω) where
  /-- The filtration of row `n`. -/
  𝓕 : ℕ → Filtration ℕ mΩ
  /-- `d n i` is the `i`-th increment of row `n`. -/
  d : ℕ → ℕ → Ω → ℝ
  /-- `k n` is the length of row `n`. -/
  k : ℕ → ℕ
  /-- Each increment is square integrable. -/
  memLp : ∀ n i, MemLp (d n i) 2 P
  /-- Martingale-difference property. -/
  mgdiff : ∀ n i, P[d n i | 𝓕 n i] =ᵐ[P] 0
  /-- `d n i` is revealed at step `i + 1` of row `n`. -/
  adapted : ∀ n i, StronglyMeasurable[𝓕 n (i + 1)] (d n i)

namespace MartDiffArray

variable {P : Measure Ω} (A : MartDiffArray P)

/-- Row sum `S_n = ∑_{i<k n} d n i`. -/
noncomputable def rowSum (n : ℕ) : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (A.k n), A.d n i ω

/-- Conditional variance of cell `(n,i)`: `v_{n,i} = E[d n i ² | 𝓕 i]`. -/
noncomputable def condVar (n i : ℕ) : Ω → ℝ := P[fun ω ↦ (A.d n i ω) ^ 2 | A.𝓕 n i]

/-- Predictable quadratic variation of row `n`: `V_n = ∑_{i<k n} v_{n,i}`. -/
noncomputable def predVar (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range (A.k n), A.condVar n i ω

/-- Conditional Lindeberg quantity `L_n(ε) = ∑_{i<k n} E[d n i ² 𝟙{|d n i|>ε} | 𝓕 i]`. -/
noncomputable def lindeberg (n : ℕ) (ε : ℝ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range (A.k n),
    (P[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | A.𝓕 n i]) ω

@[fun_prop]
lemma measurable_d (n i : ℕ) : Measurable (A.d n i) :=
  (A.adapted n i).measurable.mono ((A.𝓕 n).le (i + 1)) le_rfl

@[fun_prop]
lemma integrable_sq (n i : ℕ) :
    Integrable (fun ω ↦ (A.d n i ω) ^ 2) P := (A.memLp n i).integrable_sq

/-! ### Characterization of the cell variance

`condVar` is *defined* as `P[d n i ² | 𝓕 n i]`, a formula. What it *is* — and the only thing about
it that could be wrong — is which variable is averaged and against which σ-algebra. The
characterization says that without naming `condExp`: `condVar n i` is the `𝓕 n i`-measurable
function with the same integrals as `d n i ²` over `𝓕 n i`-sets, and nothing else is, up to a.e.
equality. The three lemmas before it are where `condVar` is checked to have those properties, and
so where which variable and which σ-algebra is recorded. -/

/-- The cell variance is known at the start of the cell. -/
lemma aestronglyMeasurable_condVar (n i : ℕ) : AEStronglyMeasurable[A.𝓕 n i] (A.condVar n i) P :=
  stronglyMeasurable_condExp.aestronglyMeasurable

/-- The cell variance is integrable on every set. -/
lemma integrableOn_condVar (n i : ℕ) (s : Set Ω) : IntegrableOn (A.condVar n i) s P :=
  integrable_condExp.integrableOn

/-- **The cell variance averages the squared increment over the cell's past.** -/
lemma setIntegral_condVar [IsFiniteMeasure P] {n i : ℕ} {s : Set Ω}
    (hs : MeasurableSet[A.𝓕 n i] s) :
    ∫ ω in s, A.condVar n i ω ∂P = ∫ ω in s, (A.d n i ω) ^ 2 ∂P :=
  setIntegral_condExp ((A.𝓕 n).le i) (A.integrable_sq n i) hs

/-- **The cell variance is the conditional second moment of the increment, and nothing else is**:
any `𝓕 n i`-measurable function, integrable on the `𝓕 n i`-sets of finite measure, with the
integrals of `d n i ²` over them, agrees a.e. with `condVar n i`. This is Mathlib's
`ae_eq_condExp_of_forall_setIntegral_eq`. -/
lemma ae_eq_condVar [IsFiniteMeasure P] {n i : ℕ} {g : Ω → ℝ}
    (hgm : AEStronglyMeasurable[A.𝓕 n i] g P)
    (hgi : ∀ s, MeasurableSet[A.𝓕 n i] s → P s < ∞ → IntegrableOn g s P)
    (hgs : ∀ s, MeasurableSet[A.𝓕 n i] s → P s < ∞ →
      ∫ ω in s, g ω ∂P = ∫ ω in s, (A.d n i ω) ^ 2 ∂P) :
    g =ᵐ[P] A.condVar n i :=
  ae_eq_condExp_of_forall_setIntegral_eq ((A.𝓕 n).le i) (A.integrable_sq n i) hgi hgs hgm

/-- **Uniform smallness of the conditional variances**: each cell variance is controlled by `ε²`
plus the whole Lindeberg sum. -/
lemma condVar_le_lindeberg [IsProbabilityMeasure P] (n i : ℕ) (hi : i < A.k n) (ε : ℝ) :
    A.condVar n i ≤ᵐ[P] fun ω ↦ ε ^ 2 + A.lindeberg n ε ω := by
  have hsq := condExp_sq_le (A.measurable_d n i) (A.memLp n i) ((A.𝓕 n).le i) ε
  have hnn : ∀ j, (0 : Ω → ℝ) ≤ᵐ[P]
      P[{ω | ε < |A.d n j ω|}.indicator (fun ω ↦ (A.d n j ω) ^ 2) | A.𝓕 n j] :=
    fun j ↦ condExp_nonneg (ae_of_all _ fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
  have hterm :
      (fun ω ↦ (P[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | A.𝓕 n i]) ω)
        ≤ᵐ[P] A.lindeberg n ε := by
    filter_upwards [ae_all_iff.mpr hnn] with ω hω
    simp only [Pi.zero_apply] at hω
    simp only [lindeberg]
    exact Finset.single_le_sum (fun j _ ↦ hω j) (Finset.mem_range.mpr hi)
  filter_upwards [hsq, hterm] with ω h1 h2
  simp only [condVar]
  linarith

lemma condVar_nonneg (n i : ℕ) : (0 : Ω → ℝ) ≤ᵐ[P] A.condVar n i :=
  condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- **The array's conditional variance is Mathlib's conditional variance.** The
martingale-difference property `P[d n i | 𝓕 n i] = 0` makes the centring in
`ProbabilityTheory.condVar` vacuous, so the uncentred conditional second moment used here agrees
a.e. with `Var[d n i; P | 𝓕 n i]`. -/
lemma condVar_ae_eq_condVar (n i : ℕ) :
    A.condVar n i =ᵐ[P] Var[A.d n i; P | A.𝓕 n i] := by
  rw [ProbabilityTheory.condVar]
  refine condExp_congr_ae ?_
  filter_upwards [A.mgdiff n i] with ω hω
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.zero_apply] at hω ⊢
  rw [hω, sub_zero]

/-- **Sum of squared conditional variances**: `∑_i v_{n,i}² ≤ (ε² + L_n(ε)) · V_n` a.e., for
every `ε`. -/
lemma sum_condVar_sq_le [IsProbabilityMeasure P] (n : ℕ) (ε : ℝ) :
    (fun ω ↦ ∑ i ∈ Finset.range (A.k n), (A.condVar n i ω) ^ 2)
      ≤ᵐ[P] fun ω ↦ (ε ^ 2 + A.lindeberg n ε ω) * A.predVar n ω := by
  have hcell : ∀ i, ∀ᵐ ω ∂P, i ∈ Finset.range (A.k n) →
      (A.condVar n i ω) ^ 2 ≤ A.condVar n i ω * (ε ^ 2 + A.lindeberg n ε ω) := by
    intro i
    by_cases hi : i ∈ Finset.range (A.k n)
    · filter_upwards [A.condVar_le_lindeberg n i (Finset.mem_range.mp hi) ε,
        A.condVar_nonneg n i] with ω h1 h2
      intro _
      simp only [Pi.zero_apply] at h2
      nlinarith [h1, h2]
    · exact ae_of_all _ fun ω hmem ↦ absurd hmem hi
  filter_upwards [ae_all_iff.mpr hcell] with ω hω
  calc ∑ i ∈ Finset.range (A.k n), (A.condVar n i ω) ^ 2
      ≤ ∑ i ∈ Finset.range (A.k n), A.condVar n i ω * (ε ^ 2 + A.lindeberg n ε ω) :=
        Finset.sum_le_sum fun i hi ↦ hω i hi
    _ = (ε ^ 2 + A.lindeberg n ε ω) * A.predVar n ω := by
        simp only [MartDiffArray.predVar]; rw [← Finset.sum_mul]; ring

/-- **Sum of the conditional-remainder majorants**:
`∑_i E[min(2t²d_i², |t|³|d_i|³) | 𝓕 i] ≤ |t|³ε·V_n + 2t²·L_n(ε)` a.e., for `ε ≥ 0`.
Together with Lemma `norm_condExp_expI_sub_le` this bounds `∑_i ‖r_{n,i}‖`. -/
lemma sum_condExp_min_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    (fun ω ↦ ∑ i ∈ Finset.range (A.k n),
        (P[fun ω ↦ min (2 * t ^ 2 * (A.d n i ω) ^ 2) (|t| ^ 3 * |A.d n i ω| ^ 3) | A.𝓕 n i]) ω)
      ≤ᵐ[P] fun ω ↦ |t| ^ 3 * ε * A.predVar n ω + 2 * t ^ 2 * A.lindeberg n ε ω := by
  have hcell : ∀ i, ∀ᵐ ω ∂P, i ∈ Finset.range (A.k n) →
      (P[fun ω ↦ min (2 * t ^ 2 * (A.d n i ω) ^ 2) (|t| ^ 3 * |A.d n i ω| ^ 3) | A.𝓕 n i]) ω ≤
        |t| ^ 3 * ε * (P[fun ω ↦ (A.d n i ω) ^ 2 | A.𝓕 n i]) ω
          + 2 * t ^ 2 *
            (P[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | A.𝓕 n i]) ω := by
    intro i
    by_cases hi : i ∈ Finset.range (A.k n)
    · filter_upwards
        [condExp_min_le (A.measurable_d n i) (A.memLp n i) hε t] with ω hω
      intro _; exact hω
    · exact ae_of_all _ fun ω hmem ↦ absurd hmem hi
  filter_upwards [ae_all_iff.mpr hcell] with ω hω
  calc ∑ i ∈ Finset.range (A.k n),
        (P[fun ω ↦ min (2 * t ^ 2 * (A.d n i ω) ^ 2) (|t| ^ 3 * |A.d n i ω| ^ 3) | A.𝓕 n i]) ω
      ≤ ∑ i ∈ Finset.range (A.k n),
          (|t| ^ 3 * ε * (P[fun ω ↦ (A.d n i ω) ^ 2 | A.𝓕 n i]) ω
            + 2 * t ^ 2 *
              (P[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | A.𝓕 n i]) ω) :=
        Finset.sum_le_sum fun i hi ↦ hω i hi
    _ = |t| ^ 3 * ε * A.predVar n ω + 2 * t ^ 2 * A.lindeberg n ε ω := by
        simp only [MartDiffArray.predVar, MartDiffArray.condVar, MartDiffArray.lindeberg,
          Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Partial row sum `S_{n,j} = ∑_{i<j} d n i`. -/
noncomputable def partialSum (n j : ℕ) : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range j, A.d n i ω

/-- Partial predictable variation `V_{n,j} = ∑_{i<j} v_{n,i}`. -/
noncomputable def partialVar (n j : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range j, A.condVar n i ω

/-- The exponential (almost-)martingale `Z_{n,j} = exp(it·S_{n,j} + (t²/2)·V_{n,j})`. -/
noncomputable def Zproc (t : ℝ) (n j : ℕ) : Ω → ℂ :=
  fun ω ↦ Complex.exp (((t * A.partialSum n j ω : ℝ) : ℂ) * I
    + ((t ^ 2 / 2 * A.partialVar n j ω : ℝ) : ℂ))

@[fun_prop]
lemma stronglyMeasurable_condVar (n i : ℕ) : StronglyMeasurable[A.𝓕 n i] (A.condVar n i) :=
  stronglyMeasurable_condExp

@[fun_prop]
lemma stronglyMeasurable_partialSum (n j : ℕ) :
    StronglyMeasurable[A.𝓕 n j] (A.partialSum n j) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact (A.adapted n i).mono ((A.𝓕 n).mono (show i + 1 ≤ j by omega))

@[fun_prop]
lemma stronglyMeasurable_partialVar (n j : ℕ) :
    StronglyMeasurable[A.𝓕 n j] (A.partialVar n j) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact (A.stronglyMeasurable_condVar n i).mono ((A.𝓕 n).mono (show i ≤ j by omega))

@[fun_prop]
lemma stronglyMeasurable_Zproc (t : ℝ) (n j : ℕ) :
    StronglyMeasurable[A.𝓕 n j] (A.Zproc t n j) := by
  refine Complex.continuous_exp.comp_stronglyMeasurable ?_
  refine ((Complex.continuous_ofReal.comp_stronglyMeasurable
    ((A.stronglyMeasurable_partialSum n j).const_mul t)).mul stronglyMeasurable_const).add ?_
  exact Complex.continuous_ofReal.comp_stronglyMeasurable
    ((A.stronglyMeasurable_partialVar n j).const_mul (t ^ 2 / 2))

/-- The `𝓕 j`-measurable factor `exp((t²/2) v_{n,j})`, the predictable part of the one-step
`Z`-increment. -/
@[fun_prop]
lemma stronglyMeasurable_expVar (t : ℝ) (n j : ℕ) :
    StronglyMeasurable[A.𝓕 n j] (fun ω ↦ Complex.exp ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ)) :=
  Complex.continuous_exp.comp_stronglyMeasurable
    (Complex.continuous_ofReal.comp_stronglyMeasurable
      ((A.stronglyMeasurable_condVar n j).const_mul (t ^ 2 / 2)))

/-- One-step factorisation of the `Z`-process:
`Z_{n,j+1} = Z_{n,j} · exp(it·d_{n,j} + (t²/2)·v_{n,j})`. -/
lemma Zproc_succ (t : ℝ) (n j : ℕ) (ω : Ω) :
    A.Zproc t n (j + 1) ω = A.Zproc t n j ω *
      Complex.exp (((t * A.d n j ω : ℝ) : ℂ) * I + ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ)) := by
  simp only [MartDiffArray.Zproc, MartDiffArray.partialSum, MartDiffArray.partialVar,
    Finset.sum_range_succ]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖Z_{n,j} ω‖ = exp((t²/2) V_{n,j} ω)`. -/
lemma norm_Zproc (t : ℝ) (n j : ℕ) (ω : Ω) :
    ‖A.Zproc t n j ω‖ = Real.exp (t ^ 2 / 2 * A.partialVar n j ω) := by
  simp only [MartDiffArray.Zproc, Complex.norm_exp]
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re]
  ring_nf

/-- The partial variance through step `i` (`V_{n,i+1} = ∑_{l≤i} v_{n,l}`) is `𝓕 i`-measurable:
it involves only `v_{n,0},…,v_{n,i}`. This predictability is what makes the truncation stopping
rule `𝟙{V_{n,i+1} ≤ B}` a legitimate (`𝓕 i`-measurable) weight. -/
@[fun_prop]
lemma stronglyMeasurable_partialVar_succ (n i : ℕ) :
    StronglyMeasurable[A.𝓕 n i] (A.partialVar n (i + 1)) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  exact (A.stronglyMeasurable_condVar n l).mono ((A.𝓕 n).mono (show l ≤ i by omega))

/-- The array truncated at predictable-variance level `B`: increment `i` is kept only while the
next partial variance `V_{n,i+1}` (which is `𝓕 i`-measurable) stays `≤ B`. Because `V` is
nondecreasing, the resulting predictable variation never exceeds `B` — there is no overshoot
(Lemma `predVar_trunc_le`). -/
noncomputable def trunc (A : MartDiffArray P) [IsFiniteMeasure P] (B : ℝ) : MartDiffArray P where
  𝓕 := A.𝓕
  k := A.k
  d n i := {ω | A.partialVar n (i + 1) ω ≤ B}.indicator (A.d n i)
  memLp n i := MemLp.indicator
    (measurableSet_le
      ((A.stronglyMeasurable_partialVar_succ n i).measurable.mono ((A.𝓕 n).le i) le_rfl)
      measurable_const).nullMeasurableSet (A.memLp n i)
  adapted n i := (A.adapted n i).indicator
    (measurableSet_le
      ((A.stronglyMeasurable_partialVar_succ n i).measurable.mono ((A.𝓕 n).mono i.le_succ) le_rfl)
      measurable_const)
  mgdiff n i := by
    refine (condExp_indicator ((A.memLp n i).integrable one_le_two)
      (measurableSet_le (A.stronglyMeasurable_partialVar_succ n i).measurable
        measurable_const)).trans ?_
    filter_upwards [A.mgdiff n i] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    by_cases hmem : ω ∈ {ω | A.partialVar n (i + 1) ω ≤ B}
    · rw [Set.indicator_of_mem hmem, hω]
    · rw [Set.indicator_of_notMem hmem]

/-- Prefix-capped sum bound: a nonnegative sequence, each term kept only while the running
partial sum stays `≤ B`, has total `≤ B` (no overshoot). The engine behind `predVar_trunc_le`. -/
lemma sum_indicator_le {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    ∑ i ∈ Finset.range j, (if ∑ l ∈ Finset.range (i + 1), v l ≤ B then v i else 0) ≤ B := by
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Finset.sum_range_succ]
    by_cases h : ∑ l ∈ Finset.range (j + 1), v l ≤ B
    · rw [ite_eq_left h]
      have hWV : ∑ i ∈ Finset.range j, (if ∑ l ∈ Finset.range (i + 1), v l ≤ B then v i else 0)
          ≤ ∑ i ∈ Finset.range j, v i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split
        · exact le_refl _
        · exact hv i
      have hsucc := Finset.sum_range_succ v j
      linarith [hWV, h, hsucc]
    · rw [ite_eq_right h, add_zero]; exact ih

lemma measurableSet_truncSet_filt (B : ℝ) (n i : ℕ) :
    MeasurableSet[A.𝓕 n i] {ω | A.partialVar n (i + 1) ω ≤ B} :=
  measurableSet_le (A.stronglyMeasurable_partialVar_succ n i).measurable measurable_const

/-- The truncated conditional variance is the original one, weighted by the (predictable) stopping
indicator: `v̄_{n,i} = 𝟙{V_{n,i+1} ≤ B} · v_{n,i}` a.e. -/
lemma condVar_trunc [IsFiniteMeasure P] (B : ℝ) (n i : ℕ) :
    (A.trunc B).condVar n i =ᵐ[P]
      {ω | A.partialVar n (i + 1) ω ≤ B}.indicator (A.condVar n i) := by
  have hsq : (fun ω ↦ ({ω | A.partialVar n (i + 1) ω ≤ B}.indicator (A.d n i) ω) ^ 2)
      = {ω | A.partialVar n (i + 1) ω ≤ B}.indicator (fun ω ↦ (A.d n i ω) ^ 2) := by
    funext ω
    by_cases h : ω ∈ {ω | A.partialVar n (i + 1) ω ≤ B}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
  have heq : (A.trunc B).condVar n i
      = P[{ω | A.partialVar n (i + 1) ω ≤ B}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | A.𝓕 n i] := by
    rw [← hsq]; rfl
  rw [heq]
  exact condExp_indicator (A.integrable_sq n i) (A.measurableSet_truncSet_filt B n i)

/-- **No overshoot**: the predictable variation of the array truncated at level `B ≥ 0` is
bounded by the constant `B`. -/
lemma predVar_trunc_le [IsProbabilityMeasure P] {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (A.trunc B).predVar n ≤ᵐ[P] fun _ ↦ B := by
  filter_upwards [ae_all_iff.mpr fun i ↦ A.condVar_trunc B n i,
    ae_all_iff.mpr fun i ↦ A.condVar_nonneg n i] with ω hcvω hnnω
  simp only [Pi.zero_apply] at hnnω
  change ∑ i ∈ Finset.range ((A.trunc B).k n), (A.trunc B).condVar n i ω ≤ B
  have hkey : ∀ i ∈ Finset.range (A.k n), (A.trunc B).condVar n i ω
      = (if ∑ l ∈ Finset.range (i + 1), A.condVar n l ω ≤ B then A.condVar n i ω else 0) := by
    intro i _
    rw [hcvω i, Set.indicator_apply]
    rfl
  rw [show (A.trunc B).k n = A.k n from rfl, Finset.sum_congr rfl hkey]
  exact sum_indicator_le hnnω hB (A.k n)

/-- The partial predictable variation is nondecreasing in the number of steps. -/
lemma partialVar_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    A.partialVar n a ≤ᵐ[P] A.partialVar n b := by
  filter_upwards [ae_all_iff.mpr fun l ↦ A.condVar_nonneg n l] with ω hω
  simp only [Pi.zero_apply] at hω
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hab))
    fun l _ _ ↦ hω l

/-- **One-step conditional increment of the `Z`-process** (heart of `clt_Z_expectation`):
`E[Z_{n,j+1} - Z_{n,j} | 𝓕 j] = Z_{n,j}·e^{(t²/2)v_{n,j}}·E[e^{itΔ_{n,j}} | 𝓕 j] - Z_{n,j}` a.e.
The factor `Z_{n,j}·e^{(t²/2)v_{n,j}}` is `𝓕 j`-measurable and is pulled out of the conditional
expectation; the remaining `e^{itΔ_{n,j}}` is the fresh randomness. -/
lemma condExp_Zproc_increment [IsProbabilityMeasure P] (t : ℝ) (n j : ℕ)
    (hZj : Integrable (A.Zproc t n j) P) (hZj1 : Integrable (A.Zproc t n (j + 1)) P) :
    P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j] =ᵐ[P]
      fun ω ↦ A.Zproc t n j ω * Complex.exp ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ) *
          (P[fun ω ↦ Complex.exp (((t * A.d n j ω : ℝ) : ℂ) * I) | A.𝓕 n j]) ω
        - A.Zproc t n j ω := by
  set g : Ω → ℂ := fun ω ↦ Complex.exp (((t * A.d n j ω : ℝ) : ℂ) * I) with hg_def
  set fac : Ω → ℂ :=
    fun ω ↦ A.Zproc t n j ω * Complex.exp ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ) with hfac_def
  have hZeq : A.Zproc t n (j + 1) = fun ω ↦ fac ω * g ω := by
    funext ω
    rw [A.Zproc_succ t n j ω, hfac_def, hg_def,
      show ((t * A.d n j ω : ℝ) : ℂ) * I + ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ)
        = ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ) + ((t * A.d n j ω : ℝ) : ℂ) * I from by ring,
      Complex.exp_add]
    ring
  have hfac_sm : StronglyMeasurable[A.𝓕 n j] fac :=
    (A.stronglyMeasurable_Zproc t n j).mul (A.stronglyMeasurable_expVar t n j)
  have hg_aesm : AEStronglyMeasurable g P :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((A.memLp n j).aestronglyMeasurable.const_mul t)).mul aestronglyMeasurable_const)
  have hg_int : Integrable g P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg_aesm (ae_of_all _ fun ω ↦ ?_)
    simp only [hg_def]
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I (t * A.d n j ω))
  have hpull : P[fun ω ↦ fac ω * g ω | A.𝓕 n j] =ᵐ[P] fun ω ↦ fac ω * (P[g | A.𝓕 n j]) ω := by
    have hfg : Integrable (fun ω ↦ (ContinuousLinearMap.mul ℝ ℂ) (fac ω) (g ω)) P := by
      simp only [ContinuousLinearMap.mul_apply']
      rw [← hZeq]; exact hZj1
    simpa only [ContinuousLinearMap.mul_apply'] using
      condExp_bilin_of_stronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ) hfac_sm hfg hg_int
  have hZ1c : P[A.Zproc t n (j + 1) | A.𝓕 n j] =ᵐ[P] fun ω ↦ fac ω * (P[g | A.𝓕 n j]) ω := by
    rw [hZeq]; exact hpull
  have hZjc : P[A.Zproc t n j | A.𝓕 n j] = A.Zproc t n j :=
    condExp_of_stronglyMeasurable ((A.𝓕 n).le j) (A.stronglyMeasurable_Zproc t n j) hZj
  filter_upwards [condExp_sub hZj1 hZj (A.𝓕 n j), hZ1c] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, congrFun hZjc ω]

/-- One-step increment of the partial predictable variation: `V_{n,j+1} = V_{n,j} + v_{n,j}`. -/
lemma partialVar_succ (n j : ℕ) (ω : Ω) :
    A.partialVar n (j + 1) ω = A.partialVar n j ω + A.condVar n j ω := by
  simp only [MartDiffArray.partialVar, Finset.sum_range_succ]

/-- **One-step norm bound for the `Z`-increment** (core estimate of `clt_Z_expectation`):
a.e. `‖E[Z_{n,j+1} - Z_{n,j} | 𝓕 j]‖` is at most
`e^{(t²/2)V_{n,j+1}}·((t⁴/4)v_{n,j}² + E[min(2t²Δ²,|t|³|Δ|³)|𝓕 j])`.
The predictable prefactor `e^{(t²/2)V_{n,j+1}}` is bounded once the array has bounded predictable
variation (`V_n ≤ B`), which is what makes the telescoped sum converge. -/
lemma norm_condExp_Zproc_increment_le [IsProbabilityMeasure P] (t : ℝ) (n j : ℕ)
    (hZj : Integrable (A.Zproc t n j) P) (hZj1 : Integrable (A.Zproc t n (j + 1)) P) :
    (fun ω ↦ ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖) ≤ᵐ[P]
      fun ω ↦ Real.exp (t ^ 2 / 2 * A.partialVar n (j + 1) ω) *
        (t ^ 4 / 4 * (A.condVar n j ω) ^ 2 +
          (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
            | A.𝓕 n j]) ω) := by
  filter_upwards [A.condExp_Zproc_increment t n j hZj hZj1,
    norm_condExp_expI_sub_le ((A.𝓕 n).le j) (A.memLp n j) (A.mgdiff n j) t,
    A.condVar_nonneg n j] with ω hinc hchar hnn
  simp only [Pi.zero_apply] at hnn
  let w : ℂ := (P[fun ω ↦ Complex.exp (((t * A.d n j ω : ℝ) : ℂ) * I) | A.𝓕 n j]) ω
  have hw : ‖w - (1 - ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ))‖
      ≤ (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
        | A.𝓕 n j]) ω := hchar
  have hfac := norm_expVar_mul_sub_one_le (v := A.condVar n j ω) hnn hw
  have hZfactor : A.Zproc t n j ω * Complex.exp ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ) * w
        - A.Zproc t n j ω
      = A.Zproc t n j ω * (Complex.exp ((t ^ 2 / 2 * A.condVar n j ω : ℝ) : ℂ) * w - 1) := by ring
  rw [hinc, hZfactor, norm_mul, A.norm_Zproc t n j ω]
  refine le_trans (mul_le_mul_of_nonneg_left hfac
    (Real.exp_pos (t ^ 2 / 2 * A.partialVar n j ω)).le) (le_of_eq ?_)
  rw [A.partialVar_succ n j ω, show t ^ 2 / 2 * (A.partialVar n j ω + A.condVar n j ω)
      = t ^ 2 / 2 * A.partialVar n j ω + t ^ 2 / 2 * A.condVar n j ω from by ring,
    Real.exp_add, mul_assoc]

/-- The `Z`-process starts at `1`: `Z_{n,0} = 1` (empty partial sum and variation). -/
lemma Zproc_zero (t : ℝ) (n : ℕ) : A.Zproc t n 0 = fun _ ↦ 1 := by
  funext ω
  simp [MartDiffArray.Zproc, MartDiffArray.partialSum, MartDiffArray.partialVar]

/-- Under a bound `V_{n,j} ω ≤ B` on the partial predictable variation, the `Z`-process is
uniformly bounded: `‖Z_{n,j} ω‖ ≤ e^{(t²/2)B}`. -/
lemma norm_Zproc_le_of_le {t : ℝ} {n j : ℕ} {B : ℝ} {ω : Ω} (h : A.partialVar n j ω ≤ B) :
    ‖A.Zproc t n j ω‖ ≤ Real.exp (t ^ 2 / 2 * B) := by
  rw [A.norm_Zproc t n j ω]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

/-- With bounded partial predictable variation (`V_{n,j} ≤ B` a.e.), `Z_{n,j}` is integrable
(it is bounded by the constant `e^{(t²/2)B}`). -/
@[fun_prop]
lemma integrable_Zproc_of_le [IsProbabilityMeasure P] (t : ℝ) (n j : ℕ) {B : ℝ}
    (h : A.partialVar n j ≤ᵐ[P] fun _ ↦ B) : Integrable (A.Zproc t n j) P := by
  refine Integrable.mono' (integrable_const (Real.exp (t ^ 2 / 2 * B)))
    ((A.stronglyMeasurable_Zproc t n j).mono ((A.𝓕 n).le j)).aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  exact A.norm_Zproc_le_of_le hω

/-- Each conditional variance is dominated by the predictable variation (all summands ≥ 0). -/
lemma condVar_le_predVar {n j : ℕ} (hj : j < A.k n) : A.condVar n j ≤ᵐ[P] A.predVar n := by
  filter_upwards [ae_all_iff.mpr fun l ↦ A.condVar_nonneg n l] with ω hω
  simp only [Pi.zero_apply] at hω
  simp only [MartDiffArray.predVar]
  exact Finset.single_le_sum (fun l _ ↦ hω l) (Finset.mem_range.mpr hj)

/-- Bounded predictable variation caps every partial predictable variation: `V_{n,j} ≤ B` a.e.
for `j ≤ k n`. -/
lemma partialVar_le_of_predVar_le {B : ℝ} {n : ℕ} (hB : A.predVar n ≤ᵐ[P] fun _ ↦ B)
    {j : ℕ} (hj : j ≤ A.k n) : A.partialVar n j ≤ᵐ[P] fun _ ↦ B := by
  filter_upwards [A.partialVar_mono n hj, hB] with ω h1 h2
  exact le_trans h1 h2

/-- With bounded predictable variation, each conditional variance is in `L²`: `0 ≤ v_{n,j} ≤ B`
a.e., so `v_{n,j}²` is dominated by the integrable `B · v_{n,j}`. -/
lemma memLp_condVar {B : ℝ} {n j : ℕ}
    (hB : A.predVar n ≤ᵐ[P] fun _ ↦ B) (hj : j < A.k n) :
    MemLp (A.condVar n j) 2 P := by
  have hb : A.condVar n j ≤ᵐ[P] fun _ ↦ B := (A.condVar_le_predVar hj).trans hB
  have haesm : AEStronglyMeasurable (A.condVar n j) P :=
    ((A.stronglyMeasurable_condVar n j).mono ((A.𝓕 n).le j)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ B * A.condVar n j ω) P := by
    have : Integrable (A.condVar n j) P := integrable_condExp
    exact this.const_mul B
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  refine Integrable.mono' hdom ((continuous_pow 2).comp_aestronglyMeasurable haesm) ?_
  filter_upwards [hb, A.condVar_nonneg n j] with ω hbω hnnω
  simp only [Pi.zero_apply] at hnnω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hbω) hnnω]

/-- **Pointwise summed one-step bound** (bounded-variance step towards `clt_Z_expectation`).
Under `V_n ≤ B` a.e., summing the one-step norm bounds over `j < k n` gives, a.e.,
`∑_j ‖E[Z_{j+1}-Z_j|𝓕 j]‖ ≤ e^{(t²/2)B}·((t⁴/4)∑_j v_{n,j}² + ∑_j E[min(2t²Δ²,|t|³|Δ|³)|𝓕 j])`. -/
lemma sum_norm_condExp_increment_le [IsProbabilityMeasure P] (t : ℝ) (n : ℕ) {B : ℝ}
    (hB : A.predVar n ≤ᵐ[P] fun _ ↦ B) :
    (fun ω ↦ ∑ j ∈ Finset.range (A.k n),
        ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖) ≤ᵐ[P]
      fun ω ↦ Real.exp (t ^ 2 / 2 * B) *
        (t ^ 4 / 4 * (∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2)
          + ∑ j ∈ Finset.range (A.k n),
              (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
                | A.𝓕 n j]) ω) := by
  have hcell : ∀ j, ∀ᵐ ω ∂P, j ∈ Finset.range (A.k n) →
      ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖ ≤
        Real.exp (t ^ 2 / 2 * B) * (t ^ 4 / 4 * (A.condVar n j ω) ^ 2 +
          (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
            | A.𝓕 n j]) ω) := by
    intro j
    by_cases hj : j ∈ Finset.range (A.k n)
    · have hj' := Finset.mem_range.mp hj
      have hZj := A.integrable_Zproc_of_le t n j (A.partialVar_le_of_predVar_le hB hj'.le)
      have hZj1 := A.integrable_Zproc_of_le t n (j + 1) (A.partialVar_le_of_predVar_le hB hj')
      filter_upwards [A.norm_condExp_Zproc_increment_le t n j hZj hZj1,
        A.partialVar_le_of_predVar_le hB hj',
        condExp_nonneg (μ := P) (m := A.𝓕 n j)
          (f := fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3))
          (ae_of_all _ fun ω ↦ le_min (by positivity) (by positivity))]
        with ω hbd hVle hr_nn
      intro _
      simp only [Pi.zero_apply] at hr_nn
      refine le_trans hbd (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVle (by positivity)))
        (add_nonneg (by positivity) hr_nn))
    · exact ae_of_all _ fun ω hmem ↦ absurd hmem hj
  filter_upwards [ae_all_iff.mpr hcell] with ω hω
  calc ∑ j ∈ Finset.range (A.k n),
        ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖
      ≤ ∑ j ∈ Finset.range (A.k n), Real.exp (t ^ 2 / 2 * B) *
          (t ^ 4 / 4 * (A.condVar n j ω) ^ 2 +
            (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
              | A.𝓕 n j]) ω) := Finset.sum_le_sum fun j hj ↦ hω j hj
    _ = Real.exp (t ^ 2 / 2 * B) *
          (t ^ 4 / 4 * (∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2)
            + ∑ j ∈ Finset.range (A.k n),
                (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
                  | A.𝓕 n j]) ω) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Integral form of the almost-martingale bound** (bounded-variance core of
`clt_Z_expectation`). Under `V_n ≤ B` a.e.,
`‖∫ Z_{n,k_n} - 1‖ ≤ e^{(t²/2)B}·((t⁴/4)∫∑_j v_{n,j}² + ∫∑_j E[min(2t²Δ²,|t|³|Δ|³)|𝓕 j])`.
The proof telescopes `∫ Z_{n,k_n} - 1 = ∑_j ∫ E[Z_{j+1}-Z_j|𝓕 j]` (tower property), then applies
the pointwise summed one-step bound `sum_norm_condExp_increment_le`. -/
lemma norm_integral_Zproc_sub_one_le [IsProbabilityMeasure P] (t : ℝ) (n : ℕ) {B : ℝ}
    (hB : A.predVar n ≤ᵐ[P] fun _ ↦ B) :
    ‖(∫ ω, A.Zproc t n (A.k n) ω ∂P) - 1‖ ≤
      Real.exp (t ^ 2 / 2 * B) *
        (t ^ 4 / 4 * (∫ ω, ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2 ∂P)
          + ∫ ω, ∑ j ∈ Finset.range (A.k n),
              (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
                | A.𝓕 n j]) ω ∂P) := by
  have hint : ∀ j, j ≤ A.k n → Integrable (A.Zproc t n j) P :=
    fun j hj ↦ A.integrable_Zproc_of_le t n j (A.partialVar_le_of_predVar_le hB hj)
  have hEnorm_int : ∀ j ∈ Finset.range (A.k n),
      Integrable (fun ω ↦ ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖) P :=
    fun j _ ↦ integrable_condExp.norm
  have hv2sum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2) P :=
    integrable_finsetSum _ fun j hj ↦ (A.memLp_condVar hB (Finset.mem_range.mp hj)).integrable_sq
  have hrsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (A.k n),
      (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
        | A.𝓕 n j]) ω) P :=
    integrable_finsetSum _ fun j _ ↦ integrable_condExp
  have hsum : ∑ j ∈ Finset.range (A.k n),
        ∫ ω, (P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω ∂P
      = (∫ ω, A.Zproc t n (A.k n) ω ∂P) - 1 := by
    have step : ∀ j ∈ Finset.range (A.k n),
        ∫ ω, (P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω ∂P
          = (∫ ω, A.Zproc t n (j + 1) ω ∂P) - (∫ ω, A.Zproc t n j ω ∂P) := by
      intro j hj
      rw [integral_condExp ((A.𝓕 n).le j)]
      exact integral_sub (hint (j + 1) (Finset.mem_range.mp hj))
        (hint j (le_of_lt (Finset.mem_range.mp hj)))
    rw [Finset.sum_congr rfl step,
      Finset.sum_range_sub (fun j ↦ ∫ ω, A.Zproc t n j ω ∂P) (A.k n), A.Zproc_zero t n]
    simp
  rw [← hsum]
  calc ‖∑ j ∈ Finset.range (A.k n),
        ∫ ω, (P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω ∂P‖
      ≤ ∑ j ∈ Finset.range (A.k n),
          ‖∫ ω, (P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω ∂P‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (A.k n),
          ∫ ω, ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖ ∂P :=
        Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _
    _ = ∫ ω, ∑ j ∈ Finset.range (A.k n),
          ‖(P[A.Zproc t n (j + 1) - A.Zproc t n j | A.𝓕 n j]) ω‖ ∂P :=
        (integral_finsetSum _ hEnorm_int).symm
    _ ≤ ∫ ω, Real.exp (t ^ 2 / 2 * B) *
          (t ^ 4 / 4 * (∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2)
            + ∑ j ∈ Finset.range (A.k n),
                (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
                  | A.𝓕 n j]) ω) ∂P :=
        integral_mono_ae (integrable_finsetSum _ hEnorm_int)
          (((hv2sum_int.const_mul (t ^ 4 / 4)).add hrsum_int).const_mul (Real.exp (t ^ 2 / 2 * B)))
          (A.sum_norm_condExp_increment_le t n hB)
    _ = Real.exp (t ^ 2 / 2 * B) *
          (t ^ 4 / 4 * (∫ ω, ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2 ∂P)
            + ∫ ω, ∑ j ∈ Finset.range (A.k n),
                (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
                  | A.𝓕 n j]) ω ∂P) := by
        rw [MeasureTheory.integral_const_mul,
          integral_add (hv2sum_int.const_mul (t ^ 4 / 4)) hrsum_int,
          MeasureTheory.integral_const_mul]

/-- The Lindeberg quantity is integrable. -/
@[fun_prop]
lemma integrable_lindeberg (n : ℕ) (ε : ℝ) : Integrable (A.lindeberg n ε) P :=
  integrable_finsetSum _ fun _ _ ↦ integrable_condExp

/-- The predictable variation is integrable. -/
@[fun_prop]
lemma integrable_predVar (n : ℕ) : Integrable (A.predVar n) P :=
  integrable_finsetSum _ fun _ _ ↦ integrable_condExp

/-- The predictable variation is nonnegative a.e. -/
lemma predVar_nonneg (n : ℕ) : (0 : Ω → ℝ) ≤ᵐ[P] A.predVar n := by
  filter_upwards [ae_all_iff.mpr fun i ↦ A.condVar_nonneg n i] with ω hω
  simp only [Pi.zero_apply] at hω ⊢
  exact Finset.sum_nonneg fun i _ ↦ hω i

/-- The predictable variation is (strongly) measurable. -/
@[fun_prop]
lemma stronglyMeasurable_predVar (n : ℕ) : StronglyMeasurable (A.predVar n) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (A.stronglyMeasurable_condVar n i).mono ((A.𝓕 n).le i)

/-- The Lindeberg quantity is (strongly) measurable. -/
@[fun_prop]
lemma stronglyMeasurable_lindeberg (n : ℕ) (ε : ℝ) : StronglyMeasurable (A.lindeberg n ε) :=
  Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    stronglyMeasurable_condExp.mono ((A.𝓕 n).le j)

/-- The Lindeberg quantity is nonnegative a.e. -/
lemma lindeberg_nonneg (n : ℕ) (ε : ℝ) : (0 : Ω → ℝ) ≤ᵐ[P] A.lindeberg n ε := by
  have hcell : ∀ j, (0 : Ω → ℝ) ≤ᵐ[P]
      (P[{ω | ε < |A.d n j ω|}.indicator (fun ω ↦ (A.d n j ω) ^ 2) | A.𝓕 n j]) :=
    fun j ↦ condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
  filter_upwards [ae_all_iff.mpr hcell] with ω hω
  simp only [Pi.zero_apply] at hω ⊢
  simp only [MartDiffArray.lindeberg]
  exact Finset.sum_nonneg fun j _ ↦ hω j

/-- The Lindeberg quantity never exceeds the predictable variation (dropping the indicators). -/
lemma lindeberg_le_predVar (n : ℕ) (ε : ℝ) : A.lindeberg n ε ≤ᵐ[P] A.predVar n := by
  have hcell : ∀ j, (P[{ω | ε < |A.d n j ω|}.indicator (fun ω ↦ (A.d n j ω) ^ 2) | A.𝓕 n j])
      ≤ᵐ[P] A.condVar n j := by
    intro j
    exact condExp_mono (m := A.𝓕 n j)
      ((A.integrable_sq n j).indicator (measurableSet_lt measurable_const (A.measurable_d n j).abs))
      (A.integrable_sq n j)
      (ae_of_all _ fun ω ↦ by
        rw [Set.indicator_apply]; split
        · exact le_refl _
        · exact sq_nonneg _)
  filter_upwards [ae_all_iff.mpr hcell] with ω hω
  simp only [MartDiffArray.lindeberg, MartDiffArray.predVar]
  exact Finset.sum_le_sum fun j _ ↦ hω j

/-- **Integral bound on the squared-variance sum** (bounded-variance): with `V_n ≤ B`,
`∫ ∑_j v_{n,j}² ≤ B·(ε² + ∫ L_n(ε))`. -/
lemma integral_sum_condVar_sq_le [IsProbabilityMeasure P] {B : ℝ} {n : ℕ}
    (hB : A.predVar n ≤ᵐ[P] fun _ ↦ B) (ε : ℝ) :
    (∫ ω, ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2 ∂P)
      ≤ B * (ε ^ 2 + ∫ ω, A.lindeberg n ε ω ∂P) := by
  have hv2_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2) P :=
    integrable_finsetSum _ fun j hj ↦ (A.memLp_condVar hB (Finset.mem_range.mp hj)).integrable_sq
  have hbound_int : Integrable (fun ω ↦ (ε ^ 2 + A.lindeberg n ε ω) * B) P :=
    (((integrable_const (ε ^ 2)).add (A.integrable_lindeberg n ε)).mul_const B)
  have hle : (fun ω ↦ ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2)
      ≤ᵐ[P] fun ω ↦ (ε ^ 2 + A.lindeberg n ε ω) * B := by
    filter_upwards [A.sum_condVar_sq_le n ε, hB, A.lindeberg_nonneg n ε] with ω h1 h2 h3
    simp only [Pi.zero_apply] at h3
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (add_nonneg (by positivity) h3))
  calc (∫ ω, ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2 ∂P)
      ≤ ∫ ω, (ε ^ 2 + A.lindeberg n ε ω) * B ∂P := integral_mono_ae hv2_int hbound_int hle
    _ = B * (ε ^ 2 + ∫ ω, A.lindeberg n ε ω ∂P) := by
        rw [MeasureTheory.integral_mul_const,
          integral_add (integrable_const _) (A.integrable_lindeberg n ε),
          MeasureTheory.integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
        ring

/-- **Integral bound on the remainder-majorant sum** (bounded-variance): with `V_n ≤ B` and
`ε ≥ 0`, `∫ ∑_j E[min(2t²Δ²,|t|³|Δ|³)|𝓕 j] ≤ |t|³·ε·B + 2t²·∫ L_n(ε)`. -/
lemma integral_sum_condExp_min_le [IsProbabilityMeasure P] {B : ℝ} {n : ℕ}
    (hB : A.predVar n ≤ᵐ[P] fun _ ↦ B) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    (∫ ω, ∑ j ∈ Finset.range (A.k n),
        (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
          | A.𝓕 n j]) ω ∂P)
      ≤ |t| ^ 3 * ε * B + 2 * t ^ 2 * ∫ ω, A.lindeberg n ε ω ∂P := by
  have hr_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (A.k n),
      (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
        | A.𝓕 n j]) ω) P :=
    integrable_finsetSum _ fun j _ ↦ integrable_condExp
  have hbound_int :
      Integrable (fun ω ↦ |t| ^ 3 * ε * A.predVar n ω + 2 * t ^ 2 * A.lindeberg n ε ω) P :=
    ((A.integrable_predVar n).const_mul (|t| ^ 3 * ε)).add
      ((A.integrable_lindeberg n ε).const_mul (2 * t ^ 2))
  have hVint : (∫ ω, A.predVar n ω ∂P) ≤ B := by
    calc (∫ ω, A.predVar n ω ∂P)
        ≤ ∫ _ω, (B : ℝ) ∂P := integral_mono_ae (A.integrable_predVar n) (integrable_const B) hB
      _ = B := by
          rw [MeasureTheory.integral_const]
          simp [measureReal_def, measure_univ]
  calc (∫ ω, ∑ j ∈ Finset.range (A.k n),
        (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
          | A.𝓕 n j]) ω ∂P)
      ≤ ∫ ω, (|t| ^ 3 * ε * A.predVar n ω + 2 * t ^ 2 * A.lindeberg n ε ω) ∂P :=
        integral_mono_ae hr_int hbound_int (A.sum_condExp_min_le n hε t)
    _ = |t| ^ 3 * ε * (∫ ω, A.predVar n ω ∂P) + 2 * t ^ 2 * ∫ ω, A.lindeberg n ε ω ∂P := by
        rw [integral_add ((A.integrable_predVar n).const_mul _)
            ((A.integrable_lindeberg n ε).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ |t| ^ 3 * ε * B + 2 * t ^ 2 * ∫ ω, A.lindeberg n ε ω ∂P := by
        have hmul : |t| ^ 3 * ε * (∫ ω, A.predVar n ω ∂P) ≤ |t| ^ 3 * ε * B :=
          mul_le_mul_of_nonneg_left hVint (mul_nonneg (by positivity) hε)
        linarith [hmul]

/-- The row sum is the partial sum through step `k n`. -/
lemma rowSum_eq_partialSum (n : ℕ) : A.rowSum n = A.partialSum n (A.k n) := rfl

/-- The row sum is measurable. -/
@[fun_prop]
lemma measurable_rowSum (n : ℕ) : Measurable (A.rowSum n) :=
  ((A.stronglyMeasurable_partialSum n (A.k n)).mono ((A.𝓕 n).le (A.k n))).measurable

/-- `‖e^{itS_n}‖ = 1`. -/
lemma norm_expI_rowSum (t : ℝ) (n : ℕ) (ω : Ω) :
    ‖Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (t * A.rowSum n ω)

/-- `e^{itS_n}` is (strongly) measurable. -/
@[fun_prop]
lemma stronglyMeasurable_expI_rowSum (t : ℝ) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)) :=
  Complex.continuous_exp.comp_stronglyMeasurable
    ((Complex.continuous_ofReal.comp_stronglyMeasurable
      (((A.stronglyMeasurable_partialSum n (A.k n)).mono ((A.𝓕 n).le (A.k n))).const_mul t)).mul
      stronglyMeasurable_const)

/-- `e^{itS_n}` is integrable (bounded by `1`). -/
@[fun_prop]
lemma integrable_expI_rowSum [IsFiniteMeasure P] (t : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)) P :=
  Integrable.mono' (integrable_const 1) (A.stronglyMeasurable_expI_rowSum t n).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ le_of_eq (A.norm_expI_rowSum t n ω))

/-- The predictable variation is the partial variation through step `k n`. -/
lemma predVar_eq_partialVar (n : ℕ) : A.predVar n = A.partialVar n (A.k n) := rfl

/-- **The partial row sums form a martingale** for the row filtration:
`S_{n,j+1} - S_{n,j} = d_{n,j}` is a martingale difference. -/
lemma martingale_partialSum [IsFiniteMeasure P] (n : ℕ) :
    Martingale (A.partialSum n) (A.𝓕 n) P := by
  have hint : ∀ j, Integrable (A.partialSum n j) P := fun j ↦
    integrable_finsetSum _ fun i _ ↦ (A.memLp n i).integrable one_le_two
  refine martingale_nat (A.stronglyMeasurable_partialSum n) hint fun j ↦ ?_
  have hS : A.partialSum n (j + 1) = A.partialSum n j + A.d n j := by
    funext ω; simp [MartDiffArray.partialSum, Finset.sum_range_succ]
  rw [hS]
  filter_upwards [condExp_add (hint j) ((A.memLp n j).integrable one_le_two) (A.𝓕 n j),
    A.mgdiff n j] with ω h1 h2
  rw [h1, Pi.add_apply, condExp_of_stronglyMeasurable ((A.𝓕 n).le j)
    (A.stronglyMeasurable_partialSum n j) (hint j)]
  simp [h2]

/-- **The predictable variation is the predictable quadratic variation of the row martingale**:
`V_n = ⟨S_{n,·}⟩_{k_n}` a.e., since both are `∑_{i<k_n} E[d_{n,i}² | 𝓕_i]`
(`predQuadVar_ae_eq_sum`). -/
lemma predVar_ae_eq_predQuadVar [IsFiniteMeasure P] (n : ℕ) :
    A.predVar n =ᵐ[P] predQuadVar (A.partialSum n) (A.𝓕 n) P (A.k n) := by
  have hS2 : ∀ j, MemLp (A.partialSum n j) 2 P := fun j ↦
    memLp_finsetSum _ fun i _ ↦ A.memLp n i
  have hd : ∀ i, (fun ω ↦ (A.partialSum n (i + 1) ω - A.partialSum n i ω) ^ 2)
      = fun ω ↦ A.d n i ω ^ 2 := fun i ↦ by
    funext ω; simp [MartDiffArray.partialSum, Finset.sum_range_succ]
  filter_upwards [predQuadVar_ae_eq_sum (A.martingale_partialSum n) hS2 (A.k n)] with ω hω
  rw [hω, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i]; rfl

/-- The characteristic-function integrand factors through the `Z`-process:
`e^{it S_n} = Z_{n,k_n} · e^{-(t²/2) V_n}` (since `Z_{n,k_n} = e^{it S_n + (t²/2) V_n}`). -/
lemma expI_rowSum_eq (t : ℝ) (n : ℕ) (ω : Ω) :
    Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
      = A.Zproc t n (A.k n) ω * Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ) := by
  simp only [MartDiffArray.Zproc, A.rowSum_eq_partialSum, A.predVar_eq_partialVar]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

open Filter in
/-- The exponential weight `e^{-(t²/2)V_n}` converges in probability to `e^{-(t²/2)σ²}` whenever
`V_n → σ²` in probability (with `V_n ≥ 0` a.e., `σ² ≥ 0`, `t ≠ 0`). Via the `1`-Lipschitz bound
`abs_exp_neg_sub_le`. This is the `W_n → 0` step feeding the bounded-convergence part of
`clt_charFun_bounded`. -/
lemma tendstoInMeasure_expNeg_predVar_sub {t : ℝ} (ht : t ≠ 0)
    {σ2 : ℝ} (hσ2 : 0 ≤ σ2) (hVnn : ∀ n, (0 : Ω → ℝ) ≤ᵐ[P] A.predVar n)
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2)) :
    TendstoInMeasure P (fun n ω ↦ Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ)
      - Complex.exp ((-(t ^ 2 / 2 * σ2) : ℝ) : ℂ)) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  rw [tendstoInMeasure_iff_dist] at hV
  intro ε hε
  set c := t ^ 2 / 2 with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hsub : ∀ n, {ω | ε ≤ dist (Complex.exp ((-(c * A.predVar n ω) : ℝ) : ℂ)
        - Complex.exp ((-(c * σ2) : ℝ) : ℂ)) 0}
      ≤ᵐ[P] {ω | ε / c ≤ dist (A.predVar n ω) σ2} := by
    intro n
    filter_upwards [hVnn n] with ω hnn hω
    have hnormeq : ‖Complex.exp ((-(c * A.predVar n ω) : ℝ) : ℂ)
          - Complex.exp ((-(c * σ2) : ℝ) : ℂ)‖
        = |Real.exp (-(c * A.predVar n ω)) - Real.exp (-(c * σ2))| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hω' : ε ≤ |Real.exp (-(c * A.predVar n ω)) - Real.exp (-(c * σ2))| := by
      have hmem : ε ≤ dist (Complex.exp ((-(c * A.predVar n ω) : ℝ) : ℂ)
          - Complex.exp ((-(c * σ2) : ℝ) : ℂ)) 0 := hω
      rwa [dist_zero_right, hnormeq] at hmem
    change ε / c ≤ dist (A.predVar n ω) σ2
    rw [Real.dist_eq]
    have hbnd := abs_exp_neg_sub_le (mul_nonneg hc0.le hnn) (mul_nonneg hc0.le hσ2)
    have hcabs : |c * A.predVar n ω - c * σ2| = c * |A.predVar n ω - σ2| := by
      rw [← mul_sub, abs_mul, abs_of_pos hc0]
    rw [hcabs] at hbnd
    rw [div_le_iff₀ hc0]
    calc ε ≤ |Real.exp (-(c * A.predVar n ω)) - Real.exp (-(c * σ2))| := hω'
      _ ≤ c * |A.predVar n ω - σ2| := hbnd
      _ = |A.predVar n ω - σ2| * c := mul_comm _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV (ε / c) (by positivity))
    (fun _ ↦ zero_le) (fun n ↦ measure_mono_ae (hsub n))

open Filter in
/-- **Almost-martingale expectation, bounded-variance form.**
If the array has predictable variation uniformly bounded by `B` (`V_n ≤ B` a.e.) and satisfies the
conditional Lindeberg condition (`L_n(ε) → 0` in probability for every `ε > 0`), then
`∫ Z_{n,k_n} → 1`. Combines the integral bound `norm_integral_Zproc_sub_one_le` with the two
variance/remainder integral bounds and bounded convergence in probability; the final double limit
sends `n → ∞` (so `∫ L_n(ε) → 0`) then `ε → 0`. -/
lemma clt_Z_expectation [IsProbabilityMeasure P] (t : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ n, A.predVar n ≤ᵐ[P] fun _ ↦ B)
    (hLindeberg : ∀ ε, 0 < ε → TendstoInMeasure P (A.lindeberg · ε) atTop 0) :
    Tendsto (fun n ↦ ∫ ω, A.Zproc t n (A.k n) ω ∂P) atTop (𝓝 1) := by
  have hEL : ∀ ε, 0 < ε → Tendsto (fun n ↦ ∫ ω, A.lindeberg n ε ω ∂P) atTop (𝓝 0) := by
    intro ε hε
    have h := tendsto_integral_of_tendstoInMeasure (C := B)
      (fun n ↦ (A.stronglyMeasurable_lindeberg n ε).aestronglyMeasurable) (fun n ↦ ?_)
      (hLindeberg ε hε)
    · simpa only [Pi.zero_apply, integral_zero] using h
    filter_upwards [A.lindeberg_nonneg n ε, A.lindeberg_le_predVar n ε, hB n] with ω h0 h1 h2
    simp only [Pi.zero_apply] at h0
    rw [Real.norm_of_nonneg h0]
    exact le_trans h1 h2
  rw [← tendsto_sub_nhds_zero_iff]
  refine (tendsto_zero_iff_norm_tendsto_zero).mpr ?_
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro η hη
  obtain ⟨ε, hε, hGη⟩ : ∃ ε, 0 < ε ∧
      Real.exp (t ^ 2 / 2 * B) * B * (t ^ 4 / 4 * ε ^ 2 + |t| ^ 3 * ε) < η := by
    let EB := Real.exp (t ^ 2 / 2 * B) * B
    have hEB0 : 0 ≤ EB := mul_nonneg (Real.exp_pos _).le hB0
    set M := EB * (t ^ 4 / 4 + |t| ^ 3) with hMdef
    have hM0 : 0 ≤ M := mul_nonneg hEB0 (by positivity)
    have hden : 0 < M + 1 := by positivity
    refine ⟨min 1 (η / (M + 1)), lt_min one_pos (by positivity), ?_⟩
    let ε := min 1 (η / (M + 1))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ η / (M + 1) := min_le_right _ _
    have hεpos : 0 < ε := lt_min one_pos (by positivity)
    have hsq : ε ^ 2 ≤ ε := by nlinarith [hεpos.le, hε1]
    have hstep : EB * (t ^ 4 / 4 * ε ^ 2 + |t| ^ 3 * ε) ≤ M * ε := by
      have hin : t ^ 4 / 4 * ε ^ 2 + |t| ^ 3 * ε ≤ (t ^ 4 / 4 + |t| ^ 3) * ε := by
        have hprod : (0 : ℝ) ≤ t ^ 4 / 4 * (ε - ε ^ 2) :=
          mul_nonneg (by positivity) (by linarith [hsq])
        nlinarith [hprod]
      calc EB * (t ^ 4 / 4 * ε ^ 2 + |t| ^ 3 * ε)
          ≤ EB * ((t ^ 4 / 4 + |t| ^ 3) * ε) := mul_le_mul_of_nonneg_left hin hEB0
        _ = M * ε := by rw [hMdef]; ring
    have hMε : M * ε < η := by
      calc M * ε ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left hε2 hM0
        _ < η := by rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith [hη, hM0]
    linarith [hstep, hMε]
  set G := Real.exp (t ^ 2 / 2 * B) * B * (t ^ 4 / 4 * ε ^ 2 + |t| ^ 3 * ε) with hGdef
  set K := Real.exp (t ^ 2 / 2 * B) * (t ^ 4 / 4 * B + 2 * t ^ 2) with hKdef
  have hF : Tendsto (fun n ↦ G + K * ∫ ω, A.lindeberg n ε ω ∂P) atTop (𝓝 G) := by
    simpa using tendsto_const_nhds.add ((hEL ε hε).const_mul K)
  filter_upwards [hF.eventually_lt_const hGη] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ?_ hn
  refine le_trans (A.norm_integral_Zproc_sub_one_le t n (hB n)) ?_
  have hmono : t ^ 4 / 4 * (∫ ω, ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2 ∂P)
        + ∫ ω, ∑ j ∈ Finset.range (A.k n),
            (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
              | A.𝓕 n j]) ω ∂P
      ≤ t ^ 4 / 4 * (B * (ε ^ 2 + ∫ ω, A.lindeberg n ε ω ∂P))
        + (|t| ^ 3 * ε * B + 2 * t ^ 2 * ∫ ω, A.lindeberg n ε ω ∂P) :=
    add_le_add (mul_le_mul_of_nonneg_left (A.integral_sum_condVar_sq_le (hB n) ε) (by positivity))
      (A.integral_sum_condExp_min_le (hB n) hε.le t)
  calc Real.exp (t ^ 2 / 2 * B) * (t ^ 4 / 4 *
          (∫ ω, ∑ j ∈ Finset.range (A.k n), (A.condVar n j ω) ^ 2 ∂P)
        + ∫ ω, ∑ j ∈ Finset.range (A.k n),
            (P[fun ω ↦ min (2 * t ^ 2 * (A.d n j ω) ^ 2) (|t| ^ 3 * |A.d n j ω| ^ 3)
              | A.𝓕 n j]) ω ∂P)
      ≤ Real.exp (t ^ 2 / 2 * B) * (t ^ 4 / 4 * (B * (ε ^ 2 + ∫ ω, A.lindeberg n ε ω ∂P))
          + (|t| ^ 3 * ε * B + 2 * t ^ 2 * ∫ ω, A.lindeberg n ε ω ∂P)) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = G + K * ∫ ω, A.lindeberg n ε ω ∂P := by rw [hGdef, hKdef]; ring

open Filter in
/-- **Characteristic-function limit, bounded-variance form.**
With `V_n ≤ B` a.e., `V_n → σ²` in probability and the conditional Lindeberg condition,
`E[e^{itS_n}] = charFun → e^{-σ²t²/2}`. The general form follows by the variance truncation. -/
lemma clt_charFun_bounded [IsProbabilityMeasure P] (t : ℝ) {B σ2 : ℝ} (hB0 : 0 ≤ B)
    (hσ2 : 0 ≤ σ2) (hB : ∀ n, A.predVar n ≤ᵐ[P] fun _ ↦ B)
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2))
    (hLindeberg : ∀ ε, 0 < ε → TendstoInMeasure P (A.lindeberg · ε) atTop 0) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I) ∂P) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2 * σ2) : ℝ) : ℂ))) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  let c : ℂ := Complex.exp ((-(t ^ 2 / 2 * σ2) : ℝ) : ℂ)
  -- bounds and measurability of the `Z`-process at the last step
  have hZbdd : ∀ n, ∀ᵐ ω ∂P, ‖A.Zproc t n (A.k n) ω‖ ≤ Real.exp (t ^ 2 / 2 * B) := fun n ↦ by
    filter_upwards [A.partialVar_le_of_predVar_le (hB n) (le_refl (A.k n))] with ω hω
    exact A.norm_Zproc_le_of_le hω
  have hZ_sm : ∀ n, StronglyMeasurable (A.Zproc t n (A.k n)) := fun n ↦
    (A.stronglyMeasurable_Zproc t n (A.k n)).mono ((A.𝓕 n).le (A.k n))
  have hZint : ∀ n, Integrable (A.Zproc t n (A.k n)) P := fun n ↦
    A.integrable_Zproc_of_le t n (A.k n) (A.partialVar_le_of_predVar_le (hB n) (le_refl (A.k n)))
  -- the exponential weight `e^{-(t²/2)V_n}` and its bound/measurability
  have hWexp_bdd : ∀ n, ∀ᵐ ω ∂P,
      ‖Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ)‖ ≤ 1 := fun n ↦ by
    filter_upwards [A.predVar_nonneg n] with ω hω
    simp only [Pi.zero_apply] at hω
    rw [Complex.norm_exp, Complex.ofReal_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have hWexp_sm : ∀ n, StronglyMeasurable
      (fun ω ↦ Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ)) := fun n ↦
    Complex.continuous_exp.comp_stronglyMeasurable
      (Complex.continuous_ofReal.comp_stronglyMeasurable
        (((A.stronglyMeasurable_predVar n).const_mul (t ^ 2 / 2)).neg))
  -- `Z · (e^{-(t²/2)V_n} - c) → 0` in expectation, via bounded convergence
  have hW : TendstoInMeasure P (fun n ω ↦ Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ)
      - c) atTop 0 := A.tendstoInMeasure_expNeg_predVar_sub ht0 hσ2 A.predVar_nonneg hV
  have hZW0 : Tendsto (fun n ↦ ∫ ω, A.Zproc t n (A.k n) ω *
      (Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ) - c) ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_tendstoInMeasure
      (g := fun n ω ↦ A.Zproc t n (A.k n) ω *
        (Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ) - c))
      (C := Real.exp (t ^ 2 / 2 * B) * (1 + ‖c‖))
      (fun n ↦ ((hZ_sm n).mul ((hWexp_sm n).sub stronglyMeasurable_const)).aestronglyMeasurable)
      (fun n ↦ ?_) (tendstoInMeasure_bdd_mul hZbdd hW)
    · simpa only [Pi.zero_apply, integral_zero] using h
    filter_upwards [hZbdd n, hWexp_bdd n] with ω hZ hWe
    rw [norm_mul]
    refine mul_le_mul hZ (le_trans (norm_sub_le _ _) (add_le_add hWe le_rfl)) (norm_nonneg _)
      (Real.exp_pos _).le
  -- assemble: `E[e^{itS_n}] = ∫ Z(e^{-..}-c) + c·∫Z → 0 + c·1 = c`
  have hfinal : Tendsto (fun n ↦ (∫ ω, A.Zproc t n (A.k n) ω *
        (Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ) - c) ∂P)
      + c * ∫ ω, A.Zproc t n (A.k n) ω ∂P) atTop (𝓝 (0 + c * 1)) :=
    hZW0.add ((A.clt_Z_expectation t hB0 hB hLindeberg).const_mul c)
  rw [zero_add, mul_one] at hfinal
  refine (tendsto_congr fun n ↦ ?_).mpr hfinal
  have hpt : (fun ω ↦ Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I))
      = fun ω ↦ A.Zproc t n (A.k n) ω *
          (Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ) - c)
        + c * A.Zproc t n (A.k n) ω := by
    funext ω; rw [A.expI_rowSum_eq t n ω]; ring
  have hZWc_int : Integrable (fun ω ↦ A.Zproc t n (A.k n) ω *
      (Complex.exp ((-(t ^ 2 / 2 * A.predVar n ω) : ℝ) : ℂ) - c)) P := by
    refine Integrable.mono' (integrable_const (Real.exp (t ^ 2 / 2 * B) * (1 + ‖c‖)))
      (((hZ_sm n).mul ((hWexp_sm n).sub stronglyMeasurable_const)).aestronglyMeasurable) ?_
    filter_upwards [hZbdd n, hWexp_bdd n] with ω hZ hWe
    rw [norm_mul]
    exact mul_le_mul hZ (le_trans (norm_sub_le _ _) (add_le_add hWe le_rfl)) (norm_nonneg _)
      (Real.exp_pos _).le
  rw [hpt, integral_add hZWc_int ((hZint n).const_mul c), MeasureTheory.integral_const_mul]

/-! ### Reduction to bounded predictable variation

The general martingale CLT is reduced to the bounded case (`clt_charFun_bounded`,
`mart_clt_bounded`) by the variance truncation `A.trunc B` with `B = σ² + 1`: on `{V_n ≤ B}` the
truncated array agrees with the original, and `P(V_n > B) → 0`. -/

/-- Within the row, every partial predictable variation is at most the full one: a.s., for all
`i < k n`, `V_{n,i+1} ≤ V_n`. -/
lemma partialVar_succ_le_predVar (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ i, i < A.k n → A.partialVar n (i + 1) ω ≤ A.predVar n ω := by
  filter_upwards [ae_all_iff.mpr fun l ↦ A.condVar_nonneg n l] with ω hω i hi
  simp only [Pi.zero_apply] at hω
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hi))
    fun l _ _ ↦ hω l

/-- On `{V_n ≤ B}`, the truncated predictable variation agrees with the original (every truncation
indicator equals `1`, since `V` is nondecreasing). -/
lemma predVar_trunc_ae_eq_of_le [IsFiniteMeasure P] (B : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, A.predVar n ω ≤ B → (A.trunc B).predVar n ω = A.predVar n ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦ A.condVar_trunc B n i, A.partialVar_succ_le_predVar n]
    with ω hcv hmo hVle
  change ∑ i ∈ Finset.range (A.k n), (A.trunc B).condVar n i ω
    = ∑ i ∈ Finset.range (A.k n), A.condVar n i ω
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hcv i]
  exact Set.indicator_of_mem (show ω ∈ {ω | A.partialVar n (i + 1) ω ≤ B} from
    le_trans (hmo i (Finset.mem_range.mp hi)) hVle) _

/-- On `{V_n ≤ B}`, the truncated row sum agrees with the original row sum. -/
lemma rowSum_trunc_ae_eq_of_le [IsFiniteMeasure P] (B : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, A.predVar n ω ≤ B → (A.trunc B).rowSum n ω = A.rowSum n ω := by
  filter_upwards [A.partialVar_succ_le_predVar n] with ω hmo hVle
  change ∑ i ∈ Finset.range (A.k n), (A.trunc B).d n i ω
    = ∑ i ∈ Finset.range (A.k n), A.d n i ω
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact Set.indicator_of_mem (show ω ∈ {ω | A.partialVar n (i + 1) ω ≤ B} from
    le_trans (hmo i (Finset.mem_range.mp hi)) hVle) _

open Filter in
/-- `P(V_n > B) → 0` when `V_n → σ²` in probability and `σ² < B`. -/
lemma tendsto_measure_predVar_gt {σ2 B : ℝ} (hσB : σ2 < B)
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2)) :
    Tendsto (fun n ↦ P {ω | B < A.predVar n ω}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hV
  have hsub : ∀ n, {ω | B < A.predVar n ω} ⊆ {ω | B - σ2 ≤ dist (A.predVar n ω) σ2} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV (B - σ2) (by linarith))
    (fun _ ↦ zero_le) (fun n ↦ measure_mono (hsub n))

/-- Truncation only shrinks the Lindeberg quantity: `L̄_n(ε) ≤ L_n(ε)` a.e. -/
lemma lindeberg_trunc_le [IsFiniteMeasure P] (B : ℝ) (n : ℕ) (ε : ℝ) :
    (A.trunc B).lindeberg n ε ≤ᵐ[P] A.lindeberg n ε := by
  have hcell : ∀ i,
      (P[{ω | ε < |(A.trunc B).d n i ω|}.indicator (fun ω ↦ ((A.trunc B).d n i ω) ^ 2) | A.𝓕 n i])
        ≤ᵐ[P] (P[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | A.𝓕 n i]) := by
    intro i
    refine condExp_mono (m := A.𝓕 n i)
      (((A.trunc B).integrable_sq n i).indicator
        (measurableSet_lt measurable_const ((A.trunc B).measurable_d n i).abs))
      ((A.integrable_sq n i).indicator (measurableSet_lt measurable_const (A.measurable_d n i).abs))
      (ae_of_all _ fun ω ↦ ?_)
    change {ω | ε < |(A.trunc B).d n i ω|}.indicator (fun ω ↦ ((A.trunc B).d n i ω) ^ 2) ω
      ≤ {ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) ω
    by_cases hmem : ω ∈ {ω | A.partialVar n (i + 1) ω ≤ B}
    · have hdeq : (A.trunc B).d n i ω = A.d n i ω := Set.indicator_of_mem hmem _
      refine le_of_eq ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hdeq]
    · have hd0 : (A.trunc B).d n i ω = 0 := Set.indicator_of_notMem hmem _
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, hd0, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, ite_self]
      exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
  filter_upwards [ae_all_iff.mpr hcell] with ω hω
  simp only [MartDiffArray.lindeberg]
  exact Finset.sum_le_sum fun i _ ↦ hω i

open Filter in
/-- The truncated predictable variation still converges in probability to `σ²`. -/
lemma tendstoInMeasure_predVar_trunc [IsFiniteMeasure P] {σ2 B : ℝ} (hσB : σ2 < B)
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2)) :
    TendstoInMeasure P (fun n ↦ (A.trunc B).predVar n) atTop (fun _ ↦ σ2) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hVd := (tendstoInMeasure_iff_dist.mp hV) ε hε
  have hgt := A.tendsto_measure_predVar_gt hσB hV
  have hsub : ∀ n, {ω | ε ≤ dist ((A.trunc B).predVar n ω) σ2} ≤ᵐ[P]
      ({ω | ε ≤ dist (A.predVar n ω) σ2} ∪ {ω | B < A.predVar n ω} : Set Ω) := by
    intro n
    filter_upwards [A.predVar_trunc_ae_eq_of_le B n] with ω heq hmem
    by_cases hle : A.predVar n ω ≤ B
    · refine Set.mem_union_left _ ?_
      have h2 : ε ≤ dist ((A.trunc B).predVar n ω) σ2 := hmem
      rw [heq hle] at h2
      exact h2
    · exact Set.mem_union_right _ (not_le.mp hle)
  have hsum : Tendsto (fun n ↦ P {ω | ε ≤ dist (A.predVar n ω) σ2}
      + P {ω | B < A.predVar n ω}) atTop (𝓝 0) := by simpa using hVd.add hgt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ (measure_mono_ae (hsub n)).trans (measure_union_le _ _))

open Filter in
/-- The truncated array still satisfies the conditional Lindeberg condition. -/
lemma tendstoInMeasure_lindeberg_trunc [IsFiniteMeasure P] (B : ℝ) (ε : ℝ)
    (hL : TendstoInMeasure P (A.lindeberg · ε) atTop 0) :
    TendstoInMeasure P (fun n ↦ (A.trunc B).lindeberg n ε) atTop 0 :=
  tendstoInMeasure_zero_of_le (fun n ↦ (A.trunc B).lindeberg_nonneg n ε)
    (fun n ↦ A.lindeberg_trunc_le B n ε) hL

open Filter in
/-- The difference `e^{itS_n} - e^{itS̄_n}` converges to `0` in probability (it vanishes on
`{V_n ≤ B}`, whose complement has vanishing probability). -/
lemma tendstoInMeasure_expI_rowSum_sub [IsProbabilityMeasure P] (t : ℝ) {σ2 B : ℝ} (hσB : σ2 < B)
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2)) :
    TendstoInMeasure P (fun n ω ↦ Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
      - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I)) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hgt := A.tendsto_measure_predVar_gt hσB hV
  have hsub : ∀ n, {ω | ε ≤ dist (Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
        - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I)) 0}
      ≤ᵐ[P] {ω | B < A.predVar n ω} := by
    intro n
    filter_upwards [A.rowSum_trunc_ae_eq_of_le B n] with ω heq hmem
    by_contra hcon
    have hle : A.predVar n ω ≤ B := not_lt.mp hcon
    have hg0 : Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
        - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I) = 0 := by
      rw [heq hle, sub_self]
    have hd : ε ≤ dist (Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
        - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I)) 0 := hmem
    rw [hg0, dist_self] at hd
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgt (fun _ ↦ zero_le)
    (fun n ↦ measure_mono_ae (hsub n))

open Filter in
/-- **Characteristic-function limit.** Under `V_n → σ²` in probability and the conditional
Lindeberg condition, `E[e^{itS_n}] → e^{-σ²t²/2}`. The predictable variation is truncated at level
`B = σ² + 1` to reduce to the bounded case `clt_charFun_bounded`. -/
lemma clt_charFun [IsProbabilityMeasure P] (t : ℝ) {σ2 : ℝ} (hσ2 : 0 ≤ σ2)
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2))
    (hLindeberg : ∀ ε, 0 < ε → TendstoInMeasure P (A.lindeberg · ε) atTop 0) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I) ∂P) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2 * σ2) : ℝ) : ℂ))) := by
  set B := σ2 + 1 with hBdef
  have hσB : σ2 < B := by rw [hBdef]; linarith
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have hbar : Tendsto (fun n ↦ ∫ ω, Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I) ∂P)
      atTop (𝓝 (Complex.exp ((-(t ^ 2 / 2 * σ2) : ℝ) : ℂ))) :=
    (A.trunc B).clt_charFun_bounded t hB0 hσ2 (fun n ↦ A.predVar_trunc_le hB0 n)
      (A.tendstoInMeasure_predVar_trunc hσB hV)
      (fun ε hε ↦ A.tendstoInMeasure_lindeberg_trunc B ε (hLindeberg ε hε))
  have hcomp : Tendsto (fun n ↦ ∫ ω, (Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
      - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I)) ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_tendstoInMeasure (C := 2)
      (g := fun n ω ↦ Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
        - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I))
      (fun n ↦ ((A.stronglyMeasurable_expI_rowSum t n).sub
        ((A.trunc B).stronglyMeasurable_expI_rowSum t n)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun ω ↦ le_trans (norm_sub_le _ _) ?_)
      (A.tendstoInMeasure_expI_rowSum_sub t hσB hV)
    · simpa only [Pi.zero_apply, integral_zero] using h
    rw [A.norm_expI_rowSum t n ω, (A.trunc B).norm_expI_rowSum t n ω]; norm_num
  have hsplit : ∀ n, (∫ ω, Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I) ∂P)
      = (∫ ω, (Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I)
          - Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I)) ∂P)
        + ∫ ω, Complex.exp (((t * (A.trunc B).rowSum n ω : ℝ) : ℂ) * I) ∂P := by
    intro n
    rw [integral_sub (A.integrable_expI_rowSum t n) ((A.trunc B).integrable_expI_rowSum t n)]
    ring
  have hcomb := hcomp.add hbar
  rw [zero_add] at hcomb
  exact (tendsto_congr hsplit).mpr hcomb

open Filter ProbabilityTheory MeasureTheory in
/-- **Martingale CLT, Lindeberg form** (Hall–Heyde). Let `(Δ_{n,i})_{i<k_n}` be a
martingale difference array with predictable quadratic variation `V_n → σ²` in probability and
satisfying the conditional Lindeberg condition. Then the row sums `S_n = ∑_i Δ_{n,i}` converge in
distribution to any `Y` with law `𝒩(0, σ²)` — the statement has the shape of Mathlib's
`tendstoInDistribution_inv_sqrt_mul_sum_sub`. For the laws of the row sums themselves take
`Y := id` on `(ℝ, 𝒩(0, σ²))` (`HasLaw.id`) and `TendstoInDistribution.tendsto`. -/
theorem mart_clt [IsProbabilityMeasure P] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ} {σ2 : ℝ} (hσ2 : 0 ≤ σ2)
    (hY : HasLaw Y (gaussianReal 0 σ2.toNNReal) P')
    (hV : TendstoInMeasure P (fun n ↦ A.predVar n) atTop (fun _ ↦ σ2))
    (hLindeberg : ∀ ε, 0 < ε → TendstoInMeasure P (A.lindeberg · ε) atTop 0) :
    TendstoInDistribution A.rowSum atTop Y (fun _ ↦ P) P' where
  forall_aemeasurable n := (A.measurable_rowSum n).aemeasurable
  aemeasurable_limit := hY.aemeasurable
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    simp only [ProbabilityMeasure.coe_mk, hY.map_eq]
    have hrhs : charFun (gaussianReal 0 σ2.toNNReal) t
        = Complex.exp ((-(t ^ 2 / 2 * σ2) : ℝ) : ℂ) := by
      rw [charFun_gaussianReal, Real.coe_toNNReal σ2 hσ2]
      push_cast
      ring_nf
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
    have hlhs : ∀ n, charFun (P.map (A.rowSum n)) t
        = ∫ ω, Complex.exp (((t * A.rowSum n ω : ℝ) : ℂ) * I) ∂P := by
      intro n
      rw [charFun_apply_real, integral_map (A.measurable_rowSum n).aemeasurable
        hcont.aestronglyMeasurable]
      simp only [← Complex.ofReal_mul]
    simp_rw [hlhs, hrhs]
    exact A.clt_charFun t hσ2 hV hLindeberg

/-! ### Single self-normalized martingale

Package the triangular-array CLT for the common case of one martingale-difference sequence `d`
normalized by a deterministic `a_n`: row `n` is `d_0/√a_n, …, d_{n-1}/√a_n`, so the row sum is
`M_n/√a_n` with `M_n = ∑_{i<n} d_i`. This is the base CLT the componentwise corollary applies
(to the per-arm sampled martingale with `a_n = V_k · n`). -/

variable (𝓕 : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ) (a : ℕ → ℝ)
  (hmemLp : ∀ i, MemLp (d i) 2 P) (hmgdiff : ∀ i, P[d i | 𝓕 i] =ᵐ[P] 0)
  (hadapted : ∀ i, StronglyMeasurable[𝓕 (i + 1)] (d i))

/-- The triangular array from a single martingale-difference sequence `d` scaled by the
deterministic normalizer `1/√(a n)` in row `n`. Its row sum is `M_n/√(a n)`, `M_n = ∑_{i<n} d_i`. -/
noncomputable def ofSeq : MartDiffArray P where
  𝓕 := fun _ ↦ 𝓕
  d n i := fun ω ↦ (√(a n))⁻¹ * d i ω
  k := id
  memLp n i := (hmemLp i).const_mul _
  mgdiff n i := by
    show P[fun ω ↦ (√(a n))⁻¹ * d i ω | 𝓕 i] =ᵐ[P] 0
    filter_upwards [condExp_const_mul (m := 𝓕 i) (√(a n))⁻¹ (d i), hmgdiff i]
      with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    rw [h1, h2, mul_zero]
  adapted n i := (hadapted i).const_mul _

/-- The row sum of `ofSeq` is `M_n/√(a n)` with `M_n = ∑_{i<n} d_i`. -/
lemma rowSum_ofSeq (n : ℕ) :
    (ofSeq 𝓕 d a hmemLp hmgdiff hadapted).rowSum n
      = fun ω ↦ (√(a n))⁻¹ * ∑ i ∈ Finset.range n, d i ω := by
  funext ω
  change ∑ i ∈ Finset.range n, (√(a n))⁻¹ * d i ω
    = (√(a n))⁻¹ * ∑ i ∈ Finset.range n, d i ω
  rw [← Finset.mul_sum]

/-- The predictable variation of `ofSeq` is `⟨M⟩_n / a_n = (1/a_n) ∑_{i<n} E[d_i²|𝓕 i]`. -/
lemma predVar_ofSeq (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    (ofSeq 𝓕 d a hmemLp hmgdiff hadapted).predVar n
      =ᵐ[P] fun ω ↦ (a n)⁻¹ * ∑ i ∈ Finset.range n, (P[fun ω ↦ (d i ω) ^ 2 | 𝓕 i]) ω := by
  have hcv : ∀ i, (ofSeq 𝓕 d a hmemLp hmgdiff hadapted).condVar n i
      = P[fun ω ↦ (a n)⁻¹ * (d i ω) ^ 2 | 𝓕 i] := by
    intro i
    change P[fun ω ↦ ((√(a n))⁻¹ * d i ω) ^ 2 | 𝓕 i]
      = P[fun ω ↦ (a n)⁻¹ * (d i ω) ^ 2 | 𝓕 i]
    congr 1
    funext ω
    rw [mul_pow, inv_pow, Real.sq_sqrt (ha n)]
  filter_upwards [ae_all_iff.mpr fun i ↦
    condExp_const_mul (m := 𝓕 i) (a n)⁻¹ (fun ω ↦ (d i ω) ^ 2)] with ω hcm
  change ∑ i ∈ Finset.range n, (ofSeq 𝓕 d a hmemLp hmgdiff hadapted).condVar n i ω
    = (a n)⁻¹ * ∑ i ∈ Finset.range n, (P[fun ω ↦ (d i ω) ^ 2 | 𝓕 i]) ω
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcv i, hcm i]

end MartDiffArray

end Array

end AlphaRAR

end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
end PartScalarDependency

section PartTarget
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction

universe u

namespace FixedStartKVTarget

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Path := C(Time, ℝ)

/-- Càdlàg real paths on the actual time interval. -/
abbrev CadlagPath := {p : Time → ℝ // IsCadlag p}

/-- Standard J1 time-change balls. An order isomorphism of the compact interval
is an increasing homeomorphism fixing both endpoints. -/
def j1Ball (p : CadlagPath) (ε : ℝ) : Set CadlagPath :=
  {q | ∃ l : Time ≃o Time, ∀ t : Time,
    |((l t : Time) : ℝ) - (t : ℝ)| < ε ∧ |q.val (l t) - p.val t| < ε}

lemma j1Ball_mono (p : CadlagPath) {ε δ : ℝ} (h : ε ≤ δ) :
    j1Ball p ε ⊆ j1Ball p δ := by
  rintro q ⟨l, hl⟩
  exact ⟨l, fun t ↦ ⟨lt_of_lt_of_le (hl t).1 h, lt_of_lt_of_le (hl t).2 h⟩⟩

def j1IsOpen (U : Set CadlagPath) : Prop :=
  ∀ p ∈ U, ∃ ε > 0, j1Ball p ε ⊆ U

/-- The literal Skorokhod J1 topology, defined by its usual time-change balls. -/
instance instJ1Topology : TopologicalSpace CadlagPath where
  IsOpen := j1IsOpen
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, Set.subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp
    obtain ⟨ε, hε, hεU⟩ := hU p hp.1
    obtain ⟨δ, hδ, hδV⟩ := hV p hp.2
    exact ⟨min ε δ, lt_min hε hδ, fun q hq ↦
      ⟨hεU (j1Ball_mono p (min_le_left _ _) hq),
       hδV (j1Ball_mono p (min_le_right _ _) hq)⟩⟩
  isOpen_sUnion := by
    intro C hC p hp
    obtain ⟨U, hUC, hpU⟩ := hp
    obtain ⟨ε, hε, hεU⟩ := hC U hUC p hpU
    exact ⟨ε, hε, fun q hq ↦ ⟨U, hUC, hεU hq⟩⟩

instance : MeasurableSpace CadlagPath := borel CadlagPath
instance : BorelSpace CadlagPath := ⟨rfl⟩

/-- The canonical embedding of continuous paths into the J1 path space. -/
def continuousToCadlag (p : Path) : CadlagPath := ⟨p, p.continuous.isCadlag⟩

lemma continuous_continuousToCadlag : Continuous continuousToCadlag := by
  apply continuous_def.mpr
  intro U hU
  change j1IsOpen U at hU
  apply Metric.isOpen_iff.mpr
  intro p hp
  obtain ⟨ε, hε, hεU⟩ := hU (continuousToCadlag p) hp
  refine ⟨ε, hε, ?_⟩
  intro q hq
  apply hεU
  refine ⟨OrderIso.refl Time, ?_⟩
  intro t
  constructor
  · simpa using hε
  · have hdist : dist (q t) (p t) < ε :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hq
    simpa [continuousToCadlag, Real.dist_eq] using hdist

/-- A single right-continuous jump at the threshold a. -/
noncomputable def upperStep (a : ℝ) (t : Time) : ℝ := if a ≤ (t : ℝ) then 1 else 0

lemma isCadlag_upperStep (a : ℝ) : IsCadlag (upperStep a) := by
  constructor
  · intro x
    by_cases hx : a ≤ (x : ℝ)
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hat : a ≤ (t : ℝ) := hx.trans (le_of_lt ht)
      simp [upperStep, hx, hat]
    · have hx' : (x : ℝ) < a := lt_of_not_ge hx
      have he : ∀ᶠ t : Time in 𝓝 x, (t : ℝ) < a :=
        continuous_subtype_val.continuousAt.eventually_lt continuousAt_const hx'
      apply tendsto_const_nhds.congr'
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      simp [upperStep, hx, not_le.mpr ht]
  · intro x
    by_cases hx : a < (x : ℝ)
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      have he : ∀ᶠ t : Time in 𝓝 x, a < (t : ℝ) :=
        continuousAt_const.eventually_lt continuous_subtype_val.continuousAt hx
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      simp [upperStep, le_of_lt ht]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hta : (t : ℝ) < a := lt_of_lt_of_le ht (le_of_not_gt hx)
      simp [upperStep, not_le.mpr hta]

variable {S : Type*} [MeasurableSpace S]

/-- The next-state kernel applied to the last entry of the finite history. -/
def historyKernel (K : Kernel S S) (n : ℕ) :
    Kernel (↥(Finset.Iic n) → S) S :=
  K.comap (fun z ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)

instance (K : Kernel S S) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (historyKernel K n) := by
  unfold historyKernel
  infer_instance

/-- The canonical Markov path measure, with the specified initial distribution. -/
noncomputable def pathLaw (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) :
    Measure (ℕ → S) := Kernel.trajMeasure μ (historyKernel K)

instance (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pathLaw K μ) := by
  unfold pathLaw
  infer_instance

noncomputable def fixedStartLaw (K : Kernel S S) [IsMarkovKernel K] (x : S) :
    Measure (ℕ → S) := pathLaw K (Measure.dirac x)

instance (K : Kernel S S) [IsMarkovKernel K] (x : S) :
    IsProbabilityMeasure (fixedStartLaw K x) := by
  unfold fixedStartLaw
  infer_instance

/-- Stationary additive partial sums, with precisely the indices used in the proof. -/
def partialSum (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ i ∈ Finset.range n, f (ω i)

omit [MeasurableSpace S] in
/-- The exact endpoint correction when the additive sum starts at time one. -/
lemma partialSum_shift (f : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    partialSum f n (fun i ↦ ω (i + 1)) - partialSum f n ω = f (ω n) - f (ω 0) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    simp only [partialSum, Finset.sum_range_succ] at ih ⊢
    linarith

/-- The actual right-continuous step path, using f(X_1),...,f(X_n). -/
noncomputable def stepRaw (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : Time → ℝ :=
  fun t ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
    f (ω (i + 1)) * upperStep ((i + 1 : ℕ) / (n : ℝ)) t

omit [MeasurableSpace S] in
lemma isCadlag_stepRaw (f : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    IsCadlag (stepRaw f n ω) := by
  have hs : IsCadlag (fun t ↦ ∑ i ∈ Finset.range n,
      f (ω (i + 1)) * upperStep ((i + 1 : ℕ) / (n : ℝ)) t) := by
    induction (Finset.range n) using Finset.induction_on with
    | empty =>
      change IsCadlag (fun _ : Time ↦ (0 : ℝ))
      exact IsCadlag.const
    | @insert i I hi ih =>
      have hh := ((IsCadlag.const (c := f (ω (i + 1)))).mul
        (isCadlag_upperStep ((i + 1 : ℕ) / (n : ℝ)))).add ih
      convert hh using 1
      ext t
      simp only [Finset.sum_insert hi, Pi.add_apply, Pi.mul_apply]
  exact IsCadlag.const.mul hs

omit [MeasurableSpace S] in
/-- The jump-sum construction is exactly the floor-indexed path in the theorem. -/
lemma stepRaw_eq_floor_sum (f : S → ℝ) (n : ℕ) (ω : ℕ → S) (t : Time) :
    stepRaw f n ω t = (Real.sqrt n)⁻¹ *
      partialSum f ⌊(n : ℝ) * (t : ℝ)⌋₊ (fun i ↦ ω (i + 1)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [stepRaw, partialSum]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfloor : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) t.property.2)
  have hfilter : (Finset.range n).filter
      (fun i ↦ ((i + 1 : ℕ) : ℝ) / n ≤ (t : ℝ)) =
      Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      have hreal : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
        simpa only [mul_comm] using (div_le_iff₀ hnpos).mp hi.2
      have hi' : i + 1 ≤ ⌊(n : ℝ) * (t : ℝ)⌋₊ :=
        (Nat.le_floor_iff' (Nat.succ_ne_zero i)).mpr hreal
      omega
    · intro hi
      refine ⟨lt_of_lt_of_le hi hfloor, ?_⟩
      have hi' : i + 1 ≤ ⌊(n : ℝ) * (t : ℝ)⌋₊ := by omega
      have hreal := (Nat.le_floor_iff' (Nat.succ_ne_zero i)).mp hi'
      apply (div_le_iff₀ hnpos).mpr
      simpa only [mul_comm] using hreal
  unfold stepRaw
  congr 1
  simp only [upperStep, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hfilter]
  rfl

noncomputable def stepPath (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : CadlagPath :=
  ⟨stepRaw f n ω, isCadlag_stepRaw f n ω⟩

lemma abs_upperStep_le_one (a : ℝ) (t : Time) : |upperStep a t| ≤ 1 := by
  unfold upperStep
  split_ifs <;> norm_num

lemma stepRaw_sub_bound (n : ℕ) (x y : ℕ → ℝ) (t : Time) :
    |stepRaw id n y t - stepRaw id n x t| ≤
      |(Real.sqrt n)⁻¹| * ∑ i ∈ Finset.range n, |y (i + 1) - x (i + 1)| := by
  unfold stepRaw
  simp only [id_eq]
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |∑ i ∈ Finset.range n,
        (y (i + 1) * upperStep ((i + 1 : ℕ) / (n : ℝ)) t -
         x (i + 1) * upperStep ((i + 1 : ℕ) / (n : ℝ)) t)|
      ≤ ∑ i ∈ Finset.range n,
        |y (i + 1) * upperStep ((i + 1 : ℕ) / (n : ℝ)) t -
         x (i + 1) * upperStep ((i + 1 : ℕ) / (n : ℝ)) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, |y (i + 1) - x (i + 1)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_upperStep_le_one _ _)

/-- A finite step path depends continuously, in J1, on its finitely many heights. -/
lemma continuous_stepPath_id (n : ℕ) : Continuous (stepPath (id : ℝ → ℝ) n) := by
  apply continuous_def.mpr
  intro U hU
  change j1IsOpen U at hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := hU (stepPath id n x) hx
  have hc : Continuous (fun y : ℕ → ℝ ↦
      |(Real.sqrt n)⁻¹| * ∑ i ∈ Finset.range n, |y (i + 1) - x (i + 1)|) := by
    fun_prop
  have he : ∀ᶠ y : ℕ → ℝ in 𝓝 x,
      |(Real.sqrt n)⁻¹| * ∑ i ∈ Finset.range n, |y (i + 1) - x (i + 1)| < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [he] with y hy
  apply hεU
  refine ⟨OrderIso.refl Time, ?_⟩
  intro t
  constructor
  · simpa using hε
  · exact lt_of_le_of_lt (stepRaw_sub_bound n x y t) hy

lemma measurable_stepPath {f : S → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (stepPath f n) := by
  have hcoords : Measurable (fun ω : ℕ → S ↦ fun i ↦ f (ω i)) := by fun_prop
  exact (continuous_stepPath_id n).measurable.comp hcoords

/-- The continuous linear interpolation of n^(-1/2) times the partial sums.
The ramp formula also defines the n = 0 path as zero. -/
noncomputable def polygonal (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : Path where
  toFun t := (Real.sqrt n)⁻¹ *
    ∑ i ∈ Finset.range n, f (ω i) * max 0 (min 1 ((n : ℝ) * (t : ℝ) - i))
  continuous_toFun := by fun_prop

lemma measurable_polygonal {f : S → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (polygonal f n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun ω : ℕ → S ↦ (Real.sqrt n)⁻¹ *
    ∑ i ∈ Finset.range n, f (ω i) * max 0 (min 1 ((n : ℝ) * (t : ℝ) - i)))
  fun_prop

/-- The finite-dimensional distributions of the actual scaled Brownian law on
continuous paths. The Gaussian covariance before scaling is min(s,t). -/
def IsScaledWienerLaw (v : ℝ≥0) (W : ProbabilityMeasure Path) : Prop :=
  ∀ (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ 1),
    HasLaw
      (fun z : Path ↦ fun t : ↥I ↦
        z ⟨(t.val : ℝ), t.val.coe_nonneg, by exact_mod_cast hI t.val t.property⟩)
      ((BrownianReal.projectiveFamily I).map
        (fun z : ↥I → ℝ ↦ fun t ↦ Real.sqrt (v : ℝ) * z t)) (W : Measure Path)

/-- The substantive fixed-start KV FCLT target. This definition contains only
original hypotheses: a reversible invariant kernel, stationary shift ergodicity,
centered L² data, and the finite stationary asymptotic variance. Brownian existence
and quenched path-space convergence are conclusions, not assumptions. -/
def PolygonalFCLTTarget : Prop :=
  ∀ (S : Type u) [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K]
    (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) (v : ℝ≥0),
    (K ∘ₘ π = π) →
    ((π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) →
    Ergodic (fun ω : ℕ → S ↦ fun n ↦ ω (n + 1)) (pathLaw K π) →
    Measurable f → MemLp f 2 π → (∫ x, f x ∂π) = 0 →
    Tendsto (fun n : ℕ ↦ variance (partialSum f n) (pathLaw K π) / n)
      atTop (𝓝 (v : ℝ)) →
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧
      ∀ᵐ x ∂π, ∀ F : Path →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, F (polygonal f n ω) ∂fixedStartLaw K x)
          atTop (𝓝 (∫ z, F z ∂(W : Measure Path)))

/-- The literal theorem target: the step paths use f(X_1),...,f(X_floor(nt)),
and all tests are bounded continuous for the genuine J1 topology. -/
def QuenchedFCLTTarget : Prop :=
  ∀ (S : Type u) [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K]
    (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) (v : ℝ≥0),
    (K ∘ₘ π = π) →
    ((π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) →
    Ergodic (fun ω : ℕ → S ↦ fun n ↦ ω (n + 1)) (pathLaw K π) →
    Measurable f → MemLp f 2 π → (∫ x, f x ∂π) = 0 →
    Tendsto (fun n : ℕ ↦
      variance (fun ω ↦ partialSum f n (fun i ↦ ω (i + 1))) (pathLaw K π) / n)
      atTop (𝓝 (v : ℝ)) →
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧
      ∀ᵐ x ∂π, ∀ F : CadlagPath →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, F (stepPath f n ω) ∂fixedStartLaw K x)
          atTop (𝓝 (∫ z, F (continuousToCadlag z) ∂(W : Measure Path)))

/-- The literal step-path test statement is precisely weak convergence on D,J1. -/
theorem j1_test_iff_path_convergence (K : Kernel S S) [IsMarkovKernel K]
    (f : S → ℝ) (hf : Measurable f) (x : S) (W : ProbabilityMeasure Path) :
    (∀ F : CadlagPath →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, F (stepPath f n ω) ∂fixedStartLaw K x)
        atTop (𝓝 (∫ z, F (continuousToCadlag z) ∂(W : Measure Path)))) ↔
    TendstoInDistribution (stepPath f) atTop continuousToCadlag
      (fun _ ↦ fixedStartLaw K x) (W : Measure Path) := by
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (measurable_stepPath hf n).aemeasurable)
    continuous_continuousToCadlag.measurable.aemeasurable).symm

/-- The bounded-continuous test conclusion is exactly weak convergence on the
continuous path space, not just convergence of finite-dimensional distributions. -/
theorem test_iff_path_convergence (K : Kernel S S) [IsMarkovKernel K]
    (f : S → ℝ) (hf : Measurable f) (x : S) (W : ProbabilityMeasure Path) :
    (∀ F : Path →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, F (polygonal f n ω) ∂fixedStartLaw K x)
        atTop (𝓝 (∫ z, F z ∂(W : Measure Path)))) ↔
    TendstoInDistribution (polygonal f) atTop (id : Path → Path)
      (fun _ ↦ fixedStartLaw K x) (W : Measure Path) := by
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (measurable_polygonal hf n).aemeasurable) measurable_id.aemeasurable).symm

/-- A genuine path-space transfer lemma: a perturbation tending to zero in the
sup norm in probability preserves the full continuous-path weak limit. -/
theorem path_limit_transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (X Y : ℕ → Ω → Path) (Z : Ω' → Path)
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hXY : TendstoInMeasure P (Y - X) atTop 0)
    (hY : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_tendstoInMeasure_sub Y Z hX hXY hY

end FixedStartKVTarget
end PartTarget

section PartKernelOperator
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace QuenchedKV.KernelOperator

variable {E : Type*} [MeasurableSpace E]
variable (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]

abbrev StateL2 := Lp ℝ 2 π
noncomputable abbrev EdgeL2 := Lp ℝ 2 (π ⊗ₘ K)

theorem swap_invariant (h : K.IsReversible π) :
    (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K := by
  apply Measure.ext_prod_iff.mpr
  intro s t hs ht
  rw [Measure.map_apply measurable_swap (hs.prod ht)]
  have hr : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by
    ext z
    exact and_comm
  rw [hr]
  simpa only [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod ht hs] using h ht hs

theorem first_preserves : MeasurePreserving Prod.fst (π ⊗ₘ K) π :=
  ⟨measurable_fst, Measure.fst_compProd π K⟩

theorem second_preserves (hπ : K ∘ₘ π = π) :
    MeasurePreserving Prod.snd (π ⊗ₘ K) π :=
  ⟨measurable_snd, (Measure.snd_compProd π K).trans hπ⟩

noncomputable def firstPull : StateL2 π →ₗᵢ[ℝ] EdgeL2 K π :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (first_preserves K π)

noncomputable def secondPull (hπ : K ∘ₘ π = π) : StateL2 π →ₗᵢ[ℝ] EdgeL2 K π :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (second_preserves K π hπ)

noncomputable def swapPull (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) :
    EdgeL2 K π →ₗᵢ[ℝ] EdgeL2 K π :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.swap ⟨measurable_swap, hs⟩

noncomputable def conditionalRow : EdgeL2 K π →L[ℝ] StateL2 π :=
  (firstPull K π).toContinuousLinearMap.adjoint

noncomputable def markov (hπ : K ∘ₘ π = π) : StateL2 π →L[ℝ] StateL2 π :=
  (conditionalRow K π).comp (secondPull K π hπ).toContinuousLinearMap

noncomputable def grad (hπ : K ∘ₘ π = π) : StateL2 π →L[ℝ] EdgeL2 K π :=
  (secondPull K π hπ).toContinuousLinearMap - (firstPull K π).toContinuousLinearMap

theorem row_norm : ‖conditionalRow K π‖ ≤ 1 := by
  simpa only [conditionalRow, LinearIsometryEquiv.norm_map] using
    (firstPull K π).norm_toContinuousLinearMap_le

theorem row_contraction (b : EdgeL2 K π) : ‖conditionalRow K π b‖ ≤ ‖b‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (row_norm K π) (norm_nonneg b)

theorem markov_norm (hπ : K ∘ₘ π = π) : ‖markov K π hπ‖ ≤ 1 := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  simpa only [one_mul] using mul_le_mul (row_norm K π) (secondPull K π hπ).norm_toContinuousLinearMap_le
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

theorem contraction (hπ : K ∘ₘ π = π) (u : StateL2 π) :
    ‖markov K π hπ u‖ ≤ ‖u‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (markov_norm K π hπ) (norm_nonneg u)

theorem swap_first (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (f : StateL2 π) : swapPull K π hs (firstPull K π f) = secondPull K π hπ f :=
  (Lp.compMeasurePreserving_comp_apply f (first_preserves K π)
    (show MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) from ⟨measurable_swap, hs⟩)).symm

theorem swap_second (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (f : StateL2 π) : swapPull K π hs (secondPull K π hπ f) = firstPull K π f :=
  (Lp.compMeasurePreserving_comp_apply f (second_preserves K π hπ)
    (show MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) from ⟨measurable_swap, hs⟩)).symm

/-- The adjoint of first-coordinate pullback is represented by integration against
the specified transition probability, even for a nonreversible kernel. -/
theorem conditionalRow_ae (F : EdgeL2 K π) :
    (conditionalRow K π F : E → ℝ) =ᵐ[π] fun x ↦ ∫ y, F (x,y) ∂K x := by
  have hF : Integrable (F : E × E → ℝ) (π ⊗ₘ K) := (Lp.memLp F).integrable (by norm_num)
  have hout := ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).2
  have hrow : Integrable (fun x ↦ ∫ y, F (x,y) ∂K x) π :=
    hout.mono' (Lp.stronglyMeasurable F).integral_kernel_prod_right'.aestronglyMeasurable
      (.of_forall fun x ↦ norm_integral_le_integral_norm _)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp (conditionalRow K π F)).integrable (by norm_num)) hrow
  intro s hs hfinite
  rw [← L2.inner_indicatorConstLp_one hs hfinite.ne, conditionalRow,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪Lp.compMeasurePreserving Prod.fst (first_preserves K π)
    (indicatorConstLp 2 hs hfinite.ne (1:ℝ)), F⟫_ℝ = _
  rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_one,
    ← Set.prod_univ, Measure.setIntegral_compProd hs MeasurableSet.univ hF.integrableOn]
  simp only [Measure.restrict_univ]

theorem markov_ae (hπ : K ∘ₘ π = π) (u : StateL2 π) :
    (markov K π hπ u : E → ℝ) =ᵐ[π] fun x ↦ ∫ y, u y ∂K x := by
  have hr := conditionalRow_ae K π (secondPull K π hπ u)
  have hp : ∀ᵐ x ∂π, ∀ᵐ y ∂K x, secondPull K π hπ u (x,y) = u y :=
    Measure.ae_ae_of_ae_compProd (Lp.coeFn_compMeasurePreserving u (second_preserves K π hπ))
  apply hr.trans
  filter_upwards [hp] with x hx using integral_congr_ae hx

theorem bilinear (hπ : K ∘ₘ π = π) (f g : StateL2 π) :
    ⟪f, markov K π hπ g⟫_ℝ = ⟪firstPull K π f, secondPull K π hπ g⟫_ℝ := by
  exact ContinuousLinearMap.adjoint_inner_right (firstPull K π).toContinuousLinearMap f (secondPull K π hπ g)

theorem symmetric (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) :
    (markov K π hπ).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪markov K π hπ f, g⟫_ℝ = ⟪f, markov K π hπ g⟫_ℝ
  rw [real_inner_comm g, bilinear, bilinear, ← (swapPull K π hs).inner_map_map]
  rw [swap_first K π hπ hs, swap_second K π hπ hs, real_inner_comm]

theorem gradient_energy (hπ : K ∘ₘ π = π) (f : StateL2 π) :
    ‖grad K π hπ f‖ ^ 2 = 2 * ⟪f, f - markov K π hπ f⟫_ℝ := by
  change ‖secondPull K π hπ f - firstPull K π f‖ ^ 2 = _
  rw [norm_sub_sq_real, (secondPull K π hπ).norm_map, (firstPull K π).norm_map,
    inner_sub_right, real_inner_self_eq_norm_sq, bilinear, real_inner_comm (firstPull K π f)]
  ring

theorem gradient_ae (hπ : K ∘ₘ π = π) (f : StateL2 π) :
    (grad K π hπ f : E × E → ℝ) =ᵐ[π ⊗ₘ K] fun z ↦ f z.2 - f z.1 := by
  exact (Lp.coeFn_sub _ _).trans <|
    (Lp.coeFn_compMeasurePreserving f (second_preserves K π hπ)).sub
      (Lp.coeFn_compMeasurePreserving f (first_preserves K π))

theorem row_of_first (u : StateL2 π) : conditionalRow K π (firstPull K π u) = u := by
  apply ext_inner_right ℝ
  intro v
  exact (ContinuousLinearMap.adjoint_inner_left (firstPull K π).toContinuousLinearMap v
    (firstPull K π u)).trans ((firstPull K π).inner_map_map u v)

theorem row_gradient (hπ : K ∘ₘ π = π) (u : StateL2 π) :
    conditionalRow K π (grad K π hπ u) = markov K π hπ u - u := by
  change conditionalRow K π (secondPull K π hπ u - firstPull K π u) = _
  rw [map_sub, row_of_first]
  rfl

omit [IsMarkovKernel K] [IsProbabilityMeasure π] in
theorem swapPull_eq_neg (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) (b : EdgeL2 K π)
    (hb : ∀ᵐ z ∂π ⊗ₘ K, b (Prod.swap z) = -b z) : swapPull K π hs b = -b := by
  apply Lp.ext
  have he : (fun z ↦ b (Prod.swap z)) =ᵐ[π ⊗ₘ K] -(b : E × E → ℝ) := hb
  exact (Lp.coeFn_compMeasurePreserving b
    (show MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) from ⟨measurable_swap, hs⟩)).trans
    (he.trans (Lp.coeFn_neg b).symm)

omit [IsMarkovKernel K] [IsProbabilityMeasure π] in
theorem ae_antisymmetric_of_swap (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) (b : EdgeL2 K π)
    (hb : swapPull K π hs b = -b) : ∀ᵐ z ∂π ⊗ₘ K, b (Prod.swap z) = -b z := by
  have hp : (swapPull K π hs b : E × E → ℝ) =ᵐ[π ⊗ₘ K] b ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving b
      (show MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) from ⟨measurable_swap, hs⟩)
  rw [hb] at hp
  exact hp.symm.trans (Lp.coeFn_neg b)

theorem swap_gradient (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (v : StateL2 π) : swapPull K π hs (grad K π hπ v) = -grad K π hπ v := by
  change swapPull K π hs (secondPull K π hπ v - firstPull K π v) =
    -(secondPull K π hπ v - firstPull K π v)
  rw [map_sub, swap_second, swap_first, neg_sub]

theorem swap_of_closed_gradients (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    {g : EdgeL2 K π} (hg : g ∈ (grad K π hπ).toLinearMap.range.topologicalClosure) :
    swapPull K π hs g = -g := by
  change g ∈ closure (Set.range (grad K π hπ)) at hg
  have hc : IsClosed {b : EdgeL2 K π | swapPull K π hs b = -b} :=
    isClosed_eq (swapPull K π hs).continuous continuous_neg
  apply closure_minimal _ hc hg
  rintro x ⟨v, rfl⟩
  exact swap_gradient K π hπ hs v

theorem divergence_gradient (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (b : EdgeL2 K π) (hb : ∀ᵐ z ∂π ⊗ₘ K, b (Prod.swap z) = -b z) (v : StateL2 π) :
    2 * ⟪-conditionalRow K π b, v⟫_ℝ = ⟪b, grad K π hπ v⟫_ℝ := by
  have hx := (swapPull K π hs).inner_map_map b (secondPull K π hπ v)
  rw [swapPull_eq_neg K π hs b hb, swap_second K π hπ hs, inner_neg_left] at hx
  change 2 * ⟪-conditionalRow K π b, v⟫_ℝ =
    ⟪b, secondPull K π hπ v - firstPull K π v⟫_ℝ
  rw [inner_neg_left, conditionalRow, ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
  change 2 * (-⟪b, firstPull K π v⟫_ℝ) =
    ⟪b, secondPull K π hπ v⟫_ℝ - ⟪b, firstPull K π v⟫_ℝ
  linarith

/-- The polarized Dirichlet identity for the transition kernel. -/
theorem gradient_pairing (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (u v : StateL2 π) : ⟪grad K π hπ u, grad K π hπ v⟫_ℝ =
      2 * ⟪u - markov K π hπ u, v⟫_ℝ := by
  have h := divergence_gradient K π hπ hs (grad K π hπ u)
    (ae_antisymmetric_of_swap K π hs _ (swap_gradient K π hπ hs u)) v
  rw [row_gradient, neg_sub] at h
  exact h.symm

/-- A Riesz corrector in the closed gradient space gives a row-centered edge
increment with its exact stationary variance. -/
theorem centered_corrector (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    {g : EdgeL2 K π} {f : StateL2 π}
    (hg : g ∈ (grad K π hπ).toLinearMap.range.topologicalClosure)
    (hpair : ∀ v, ⟪g, grad K π hπ v⟫_ℝ = 2 * ⟪f, v⟫_ℝ) :
    (∀ᵐ z ∂π ⊗ₘ K, g (Prod.swap z) = -g z) ∧ conditionalRow K π g = -f ∧
      conditionalRow K π (g + firstPull K π f) = 0 ∧
      ‖g + firstPull K π f‖ ^ 2 = ‖g‖ ^ 2 - ‖f‖ ^ 2 := by
  have ha := ae_antisymmetric_of_swap K π hs _ (swap_of_closed_gradients K π hπ hs hg)
  have hr : conditionalRow K π g = -f := by
    apply ext_inner_right ℝ
    intro v
    have h := divergence_gradient K π hπ hs g ha v
    rw [inner_neg_left, hpair] at h
    rw [inner_neg_left]
    linarith
  refine ⟨ha, hr, ?_, ?_⟩
  · rw [map_add, hr, row_of_first, neg_add_cancel]
  · have hinner : ⟪g, firstPull K π f⟫_ℝ = ⟪conditionalRow K π g, f⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left (firstPull K π).toContinuousLinearMap f g).symm
    rw [norm_add_sq_real, hinner, hr, inner_neg_left, real_inner_self_eq_norm_sq,
      (firstPull K π).norm_map]
    ring

theorem resolvent_exists (hπ : K ∘ₘ π = π) {lam : ℝ} (hlam : 0 < lam) (h : StateL2 π) :
    ∃ u : StateL2 π, (1 + lam) • u - markov K π hπ u = h := by
  let r : ℝ := (1 + lam)⁻¹
  let T := r • markov K π hπ
  have hc : 0 < 1 + lam := by linarith
  have hr : 0 < r := inv_pos.mpr hc
  have hr1 : r < 1 := (inv_lt_one₀ hc).mpr (by linarith)
  have hT : ‖T‖ < 1 := by
    calc
      ‖T‖ = r * ‖markov K π hπ‖ := by simp [T, norm_smul, abs_of_pos hr]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (markov_norm K π hπ) hr.le
      _ < 1 := by simpa using hr1
  obtain ⟨U, hU⟩ := IsUnit.one_sub_of_norm_lt_one hT
  let v := (↑U⁻¹ : StateL2 π →L[ℝ] StateL2 π) (r • h)
  refine ⟨v, ?_⟩
  have hv : v - r • markov K π hπ v = r • h := by
    change (1 - T : StateL2 π →L[ℝ] StateL2 π) v = r • h
    rw [← hU]
    change ((↑U : StateL2 π →L[ℝ] StateL2 π) * ↑U⁻¹) (r • h) = _
    simp
  have HH := congrArg (fun z : StateL2 π ↦ (1 + lam) • z) hv
  simpa [smul_sub, smul_smul, r, hc.ne'] using HH

/-- The Hilbert resolvent simultaneously satisfies its literal row equation outside
a π-null set. -/
theorem resolvent_exists_ae (hπ : K ∘ₘ π = π) {lam : ℝ} (hlam : 0 < lam) (h : StateL2 π) :
    ∃ u : StateL2 π, (1 + lam) • u - markov K π hπ u = h ∧
      ∀ᵐ x ∂π, u x - (∫ y, u y ∂K x) = h x - lam * u x := by
  obtain ⟨u, hu⟩ := resolvent_exists K π hπ hlam h
  refine ⟨u, hu, ?_⟩
  have hs := Lp.coeFn_sub ((1 + lam) • u) (markov K π hπ u)
  rw [hu] at hs
  filter_upwards [hs, Lp.coeFn_smul (1 + lam) u, markov_ae K π hπ u] with x hx hsx hqx
  change h x = ((1 + lam) • u) x - (markov K π hπ u) x at hx
  change ((1 + lam) • u) x = (1 + lam) * u x at hsx
  rw [hsx, hqx] at hx
  linarith

end QuenchedKV.KernelOperator
end PartKernelOperator

section PartPathKernel
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ProbabilityTheory InnerProductSpace
open FixedStartKVTarget Preorder

namespace QuenchedKV.PathKernel

variable {S : Type*} [MeasurableSpace S]
variable (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The zeroth coordinate of the canonical Markov path has precisely the initial law. -/
theorem coord_zero :
    (pathLaw K μ).map (fun ω ↦ ω 0) = μ := by
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ S)
  have hinit : (pathLaw K μ).map (frestrictLe 0) = μ.map e.symm := by
    rw [pathLaw, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  convert (e.symm.map_symm_map (μ := μ)) using 1
  rw [← hinit]
  change _ = Measure.map e ((pathLaw K μ).map (frestrictLe 0))
  rw [Measure.map_map e.measurable (measurable_frestrictLe _)]
  rfl

/-- Pushing a history-and-next-state distribution through a measurable readout of
the history, when the next-state kernel factors through that readout. -/
theorem map_compProd_read {H : Type*} [MeasurableSpace H]
    (ν : Measure H) [IsProbabilityMeasure ν] (r : H → S) (hr : Measurable r) :
    (ν ⊗ₘ K.comap r hr).map (fun z ↦ (r z.1,z.2)) = (ν.map r) ⊗ₘ K := by
  have hmap : Measurable (fun z : H × S ↦ (r z.1,z.2)) :=
    (hr.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hr]
  rfl

/-- Pushing a history-plus-next-state law along the final history coordinate gives
the Markov edge law, starting at the marginal of that coordinate. -/
theorem edge_marginal (n : ℕ) :
    (pathLaw K μ).map (fun ω ↦ (ω n, ω (n+1))) =
      (pathLaw K μ).map (fun ω ↦ ω n) ⊗ₘ K := by
  let L := pathLaw K μ
  let r : (↥(Finset.Iic n) → S) → S := fun z ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let past : (ℕ → S) → (↥(Finset.Iic n) → S) := frestrictLe n
  let j : (ℕ → S) → (↥(Finset.Iic n) → S) × S := fun ω ↦ (past ω,ω (n+1))
  let v : ((↥(Finset.Iic n) → S) × S) → S × S := fun z ↦ (r z.1,z.2)
  have mr : Measurable r := measurable_pi_apply _
  have mp : Measurable past := measurable_frestrictLe _
  have mj : Measurable j := mp.prodMk (measurable_pi_apply _)
  have mv : Measurable v := (mr.comp measurable_fst).prodMk measurable_snd
  have joint : L.map past ⊗ₘ historyKernel K n = L.map j :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ S) (κ := historyKernel K) (μ₀ := μ) (a := n)
  calc
    L.map (v ∘ j) = (L.map j).map v := (Measure.map_map mv mj).symm
    _ = ((L.map past) ⊗ₘ historyKernel K n).map v :=
      congrArg (Measure.map v) joint.symm
    _ = ((L.map past).map r) ⊗ₘ K := map_compProd_read K (L.map past) r mr
    _ = L.map (r ∘ past) ⊗ₘ K := congrArg (fun ν ↦ ν ⊗ₘ K) (Measure.map_map mr mp)

/-- Time marginals of the canonical path obey the Markov recursion. -/
theorem coord_succ (n : ℕ) :
    (pathLaw K μ).map (fun ω ↦ ω (n+1)) =
      K ∘ₘ (pathLaw K μ).map (fun ω ↦ ω n) := by
  rw [← Measure.snd_compProd, ← edge_marginal K μ n]
  exact (Measure.snd_map_prodMk (measurable_pi_apply n) (measurable_pi_apply (n+1))).symm

theorem coord_iterate (n : ℕ) :
    (pathLaw K μ).map (fun ω ↦ ω n) = (fun ν : Measure S ↦ K ∘ₘ ν)^[n] μ := by
  induction n with
  | zero => exact coord_zero K μ
  | succ n ih => rw [coord_succ, ih, Function.iterate_succ_apply']

theorem coord_pow (x : S) (n : ℕ) :
    (pathLaw K (Measure.dirac x)).map (fun ω ↦ ω n) = (K ^ n) x := by
  induction n with
  | zero => exact coord_zero K (Measure.dirac x)
  | succ n ih => rw [coord_succ, ih, pow_succ']; rfl

theorem isMarkov_pow (n : ℕ) : IsMarkovKernel (K ^ n) := by
  induction n with
  | zero => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel S S))
  | succ n ih => rw [pow_succ']; exact Kernel.IsMarkovKernel.comp K (K ^ n)

theorem coord_stationary (hinv : K ∘ₘ μ = μ) (n : ℕ) :
    (pathLaw K μ).map (fun ω ↦ ω n) = μ := by
  induction n with
  | zero => exact coord_zero K μ
  | succ n ih => rw [coord_succ, ih, hinv]

theorem edge_stationary (hinv : K ∘ₘ μ = μ) (n : ℕ) :
    (pathLaw K μ).map (fun ω ↦ (ω n, ω (n+1))) = μ ⊗ₘ K := by
  rw [edge_marginal, coord_stationary K μ hinv]

/-- The given one-step kernel predicts any integrable measurable function of the
entire history together with the next state, on arbitrary measurable state spaces. -/
theorem condExp_history (n : ℕ) (b : ((↥(Finset.Iic n) → S) × S) → ℝ)
    (hb : Measurable b)
    (hi : Integrable (fun ω : ℕ → S ↦ b (frestrictLe n ω,ω (n+1))) (pathLaw K μ)) :
    (pathLaw K μ)[fun ω : ℕ → S ↦ b (frestrictLe n ω,ω (n+1)) | Filtration.piLE n] =ᵐ[pathLaw K μ]
       fun ω ↦ ∫ y, b (frestrictLe n ω,y) ∂K (ω n) := by
  let H := ↥(Finset.Iic n) → S
  let L := pathLaw K μ
  let p : (ℕ → S) → H := frestrictLe n
  let j : (ℕ → S) → H × S := fun ω ↦ (p ω,ω (n+1))
  let κ := historyKernel K n
  let R : H → ℝ := fun z ↦ ∫ y, b (z,y) ∂κ z
  have mp : Measurable p := measurable_frestrictLe _
  have mj : Measurable j := mp.prodMk (measurable_pi_apply _)
  have mr : StronglyMeasurable R := hb.stronglyMeasurable.integral_kernel_prod_right'
  have joint : L.map p ⊗ₘ κ = L.map j :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ S) (κ := historyKernel K) (μ₀ := μ) (a := n)
  have hj : Integrable b (L.map j) :=
    (integrable_map_measure hb.stronglyMeasurable.aestronglyMeasurable mj.aemeasurable).mpr hi
  have hprod : Integrable b (L.map p ⊗ₘ κ) := joint ▸ hj
  have hnorm := ((Measure.integrable_compProd_iff hprod.aestronglyMeasurable).mp hprod).2
  have hri : Integrable R (L.map p) := hnorm.mono' mr.aestronglyMeasurable
    (.of_forall fun z ↦ norm_integral_le_integral_norm _)
  rw [Filtration.piLE_eq_comap_frestrictLe]
  apply Filter.EventuallyEq.symm
  change (R ∘ p) =ᵐ[L] L[b ∘ j | MeasurableSpace.pi.comap p]
  apply ae_eq_condExp_of_forall_setIntegral_eq mp.comap_le hi
  · exact fun _ _ _ ↦ (hri.comp_measurable mp).integrableOn
  · rintro _ ⟨s, hs, rfl⟩ _
    calc
      _ = ∫ z in s, R z ∂L.map p := (setIntegral_map hs mr.aestronglyMeasurable mp.aemeasurable).symm
      _ = ∫ z in s ×ˢ Set.univ, b z ∂(L.map p ⊗ₘ κ) := by
        simpa only [Measure.restrict_univ] using
          (Measure.setIntegral_compProd hs MeasurableSet.univ hprod.integrableOn).symm
      _ = ∫ z in s ×ˢ Set.univ, b z ∂L.map j := by rw [joint]
      _ = _ := by
        simpa only [j,Function.comp_apply,Set.mk_preimage_prod,Set.preimage_univ,Set.inter_univ] using
          (setIntegral_map (hs.prod MeasurableSet.univ) hb.stronglyMeasurable.aestronglyMeasurable mj.aemeasurable)
  · exact (mr.comp_measurable (comap_measurable (m := MeasurableSpace.pi) p)).aestronglyMeasurable

/-- Conditional expectation of an integrable function of adjacent states. -/
theorem condExp_edge (n : ℕ) (b : S × S → ℝ) (hb : Measurable b)
    (hi : Integrable (fun ω : ℕ → S ↦ b (ω n,ω (n+1))) (pathLaw K μ)) :
    (pathLaw K μ)[fun ω : ℕ → S ↦ b (ω n,ω (n+1)) | Filtration.piLE n] =ᵐ[pathLaw K μ]
       fun ω ↦ ∫ y, b (ω n,y) ∂K (ω n) := by
  let r : (↥(Finset.Iic n) → S) → S := fun z ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have mr : Measurable r := measurable_pi_apply _
  exact condExp_history K μ n (fun z ↦ b (r z.1,z.2))
    (hb.comp ((mr.comp measurable_fst).prodMk measurable_snd)) hi

theorem measurable_coord_past {i n : ℕ} (hi : i ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S) n] (fun ω : ℕ → S ↦ ω i) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hp := comap_measurable (m := @MeasurableSpace.pi (↥(Finset.Iic n)) (fun _ ↦ S) _)
    (frestrictLe (π := fun _ : ℕ ↦ S) n)
  exact (measurable_pi_apply (X := fun _ : ↥(Finset.Iic n) ↦ S)
    ⟨i, Finset.mem_Iic.mpr hi⟩).comp hp

theorem coord_preserves (hinv : K ∘ₘ μ = μ) (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → S ↦ ω n) (pathLaw K μ) μ :=
  ⟨measurable_pi_apply _, coord_stationary K μ hinv n⟩

open QuenchedKV.KernelOperator in
theorem lag_integral_step (hinv : K ∘ₘ μ = μ)
    (u v : StateL2 μ) {i n : ℕ} (hi : i ≤ n) :
    (∫ ω : ℕ → S, u (ω i) * v (ω (n+1)) ∂pathLaw K μ) =
      ∫ ω : ℕ → S, u (ω i) * (markov K μ hinv v) (ω n) ∂pathLaw K μ := by
  let L := pathLaw K μ
  let U : (ℕ → S) → ℝ := fun ω ↦ u (ω i)
  let V : (ℕ → S) → ℝ := fun ω ↦ v (ω (n+1))
  have hmU : StronglyMeasurable[Filtration.piLE n] U :=
    (Lp.stronglyMeasurable u).comp_measurable (measurable_coord_past hi)
  have hU : MemLp U 2 L := (Lp.memLp u).comp_measurePreserving (coord_preserves K μ hinv i)
  have hV : MemLp V 2 L := (Lp.memLp v).comp_measurePreserving (coord_preserves K μ hinv (n+1))
  have hiV : Integrable V L := hV.integrable (by norm_num)
  have hj := condExp_edge K μ n (fun z ↦ v z.2) ((Lp.stronglyMeasurable v).measurable.comp measurable_snd) hiV
  have hr := (coord_preserves K μ hinv n).quasiMeasurePreserving.ae (markov_ae K μ hinv v)
  have hp := condExp_mul_of_stronglyMeasurable_left (μ := L) hmU (hU.integrable_mul hV) hiV
  calc
    _ = ∫ ω, L[U * V | Filtration.piLE n] ω ∂L :=
      (integral_condExp (f := U * V) (Filtration.piLE.le n)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hp, hj, hr] with ω hprod hnext hrow
      change _ = U ω * (L[V | Filtration.piLE n]) ω at hprod
      change (L[V | Filtration.piLE n]) ω = ∫ y, v y ∂K (ω n) at hnext
      change markov K μ hinv v (ω n) = ∫ y, v y ∂K (ω n) at hrow
      exact hprod.trans (congrArg (U ω * ·) (hnext.trans hrow.symm))

open QuenchedKV.KernelOperator in
/-- The stationary path law realizes the powers of the Hilbert-space Markov operator. -/
theorem lag_inner (hinv : K ∘ₘ μ = μ)
    (u v : StateL2 μ) (i k : ℕ) :
    (∫ ω : ℕ → S, u (ω i) * v (ω (i+k)) ∂pathLaw K μ) =
      ⟪u, ((markov K μ hinv) ^ k) v⟫_ℝ := by
  induction k generalizing v with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_apply_eq_self, L2.inner_def, Real.inner_apply]
    let g : S → ℝ := fun x ↦ u x * v x
    have hg : StronglyMeasurable g := (Lp.stronglyMeasurable u).mul (Lp.stronglyMeasurable v)
    exact (integral_map (μ := pathLaw K μ) (measurable_pi_apply i).aemeasurable
      hg.aestronglyMeasurable).symm.trans
        (congrArg (fun ν : Measure S ↦ ∫ x, g x ∂ν) (coord_stationary K μ hinv i))
  | succ k ih =>
    rw [show i + (k + 1) = (i+k)+1 by omega,
      lag_integral_step K μ hinv u v (Nat.le_add_right i k), ih,
      pow_succ, mul_apply_eq_comp]

/-- Markov operator on arbitrary measurable nonnegative functions. -/
noncomputable def push (g : S → ℝ≥0∞) (x : S) : ℝ≥0∞ := ∫⁻ y, g y ∂K x

omit [IsMarkovKernel K] in
theorem measurable_push {g : S → ℝ≥0∞} (h : Measurable g) : Measurable (push K g) :=
  h.lintegral_kernel

private theorem factor_pair {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z : S × S, f z.1 * g z.2 ∂(μ ⊗ₘ K)) = ∫⁻ x, f x * push K g x ∂μ := by
  have hm : Measurable (fun z : S × S ↦ f z.1 * g z.2) := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  exact (Measure.lintegral_compProd hm).trans (lintegral_congr fun x ↦ lintegral_const_mul (f x) hg)

theorem reversible_pair (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
    {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * push K g x ∂μ) = ∫⁻ x, g x * push K f x ∂μ := by
  let d : S × S → ℝ≥0∞ := fun z ↦ f z.1 * g z.2
  have hd : Measurable d := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hswap := congrArg (fun ν : Measure (S × S) ↦ ∫⁻ z, d z ∂ν) hs
  rw [lintegral_map hd measurable_swap] at hswap
  rw [← factor_pair K μ hf hg, ← factor_pair K μ hg hf]
  exact hswap.symm.trans (lintegral_congr fun z ↦ mul_comm _ _)

noncomputable def transfer (K : Kernel S S) : List (S → ℝ≥0∞) → (S → ℝ≥0∞) → S → ℝ≥0∞
  | [], q => q
  | f :: fs, q => fun x ↦ f x * push K (transfer K fs q) x

omit [IsMarkovKernel K] in
private theorem transfer_meas (fs : List (S → ℝ≥0∞)) {q : S → ℝ≥0∞}
    (hs : ∀ f ∈ fs, Measurable f) (hq : Measurable q) : Measurable (transfer K fs q) := by
  induction fs with
  | nil => exact hq
  | cons f fs ih => exact (hs f (by simp)).mul (measurable_push K (ih (fun g hg ↦ hs g (by simp [hg]))))

omit [IsMarkovKernel K] in
private theorem transfer_append (fs gs : List (S → ℝ≥0∞)) (q : S → ℝ≥0∞) :
    transfer K (fs ++ gs) q = transfer K fs (transfer K gs q) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [transfer, ih]

private theorem transfer_reversal (hswap : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
    (fs : List (S → ℝ≥0∞)) (hfs : ∀ f ∈ fs, Measurable f)
    (p q : S → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q) :
    (∫⁻ x, push K p x * transfer K fs q x ∂μ) =
      ∫⁻ x, push K q x * transfer K fs.reverse p x ∂μ := by
  induction fs generalizing p q with
  | nil => simpa [transfer, mul_comm] using reversible_pair K μ hswap hq hp
  | cons f fs ih =>
    have hf : Measurable f := hfs f (by simp)
    have hf' : ∀ g ∈ fs, Measurable g := fun g hg ↦ hfs g (by simp [hg])
    let t : S → ℝ≥0∞ := fun x ↦ f x * push K p x
    have ht : Measurable t := hf.mul (measurable_push K hp)
    have hT : Measurable (transfer K fs q) := transfer_meas K fs hf' hq
    calc
      _ = ∫⁻ x, t x * push K (transfer K fs q) x ∂μ :=
        lintegral_congr fun x ↦ by simp only [transfer, t]; ac_rfl
      _ = ∫⁻ x, push K t x * transfer K fs q x ∂μ :=
        (reversible_pair K μ hswap ht hT).trans (lintegral_congr fun x ↦ mul_comm _ _)
      _ = ∫⁻ x, push K q x * transfer K fs.reverse t x ∂μ := ih hf' t q ht hq
      _ = _ := by rw [List.reverse_cons, transfer_append]; rfl

private theorem push_one : push K (fun _ ↦ 1) = fun _ ↦ 1 := by
  funext x
  simp [push]

private theorem transfer_reverse_one (hswap : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
    (fs : List (S → ℝ≥0∞)) (hfs : ∀ f ∈ fs, Measurable f) :
    (∫⁻ x, transfer K fs (fun _ ↦ 1) x ∂μ) = ∫⁻ x, transfer K fs.reverse (fun _ ↦ 1) x ∂μ := by
  simpa only [push_one, one_mul] using
    transfer_reversal K μ hswap fs hfs (fun _ ↦ 1) (fun _ ↦ 1) measurable_const measurable_const

/-- The conditional transition identity integrated against a measurable function of the whole past. -/
theorem lintegral_past_next (n : ℕ) (a : (↥(Finset.Iic n) → S) → ℝ≥0∞) (ha : Measurable a)
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω : ℕ → S, a (frestrictLe n ω) * g (ω (n+1)) ∂pathLaw K μ) =
      ∫⁻ ω : ℕ → S, a (frestrictLe n ω) * push K g (ω n) ∂pathLaw K μ := by
  let L := pathLaw K μ
  let H := ↥(Finset.Iic n) → S
  let p : (ℕ → S) → H := frestrictLe n
  let r : H → S := fun z ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let j : (ℕ → S) → H × S := fun ω ↦ (p ω,ω (n+1))
  let h : H × S → ℝ≥0∞ := fun z ↦ a z.1 * g z.2
  have mp : Measurable p := measurable_frestrictLe _
  have mr : Measurable r := measurable_pi_apply _
  have mj : Measurable j := mp.prodMk (measurable_pi_apply _)
  have mh : Measurable h := (ha.comp measurable_fst).mul (hg.comp measurable_snd)
  have joint : L.map p ⊗ₘ historyKernel K n = L.map j :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ S) (κ := historyKernel K) (μ₀ := μ) (a := n)
  calc
    _ = ∫⁻ z, h z ∂(L.map j) := (lintegral_map mh mj).symm
    _ = ∫⁻ z, h z ∂(L.map p ⊗ₘ historyKernel K n) := congrArg (fun ν ↦ ∫⁻ z, h z ∂ν) joint.symm
    _ = ∫⁻ z, ∫⁻ y, h (z,y) ∂historyKernel K n z ∂L.map p := Measure.lintegral_compProd mh
    _ = ∫⁻ z, a z * push K g (r z) ∂L.map p := lintegral_congr fun z ↦ lintegral_const_mul (a z) hg
    _ = _ := lintegral_map (ha.mul ((measurable_push K hg).comp mr)) mp

noncomputable def observe : List (S → ℝ≥0∞) → (ℕ → S) → ℝ≥0∞
  | [], _ => 1
  | f :: fs, ω => f (ω fs.length) * observe fs ω

private theorem observe_meas (fs : List (S → ℝ≥0∞)) (hm : ∀ f ∈ fs, Measurable f) :
    Measurable (observe fs) := by
  induction fs with
  | nil => exact measurable_const
  | cons f fs ih =>
    exact ((hm f (by simp)).comp (measurable_pi_apply _)).mul (ih fun g hg ↦ hm g (by simp [hg]))

omit [MeasurableSpace S] in
private theorem observe_congr (fs : List (S → ℝ≥0∞)) {ω η : ℕ → S}
    (h : ∀ i < fs.length, ω i = η i) : observe fs ω = observe fs η := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    show f (ω fs.length) * observe fs ω = f (η fs.length) * observe fs η
    exact congrArg₂ (· * ·) (congrArg f (h _ (by simp))) (ih fun i hi ↦ h i (by simp [Nat.lt_succ_of_lt hi]))

private def fill (n : ℕ) (z : ↥(Finset.Iic n) → S) (i : ℕ) : S :=
  z ⟨min i n, Finset.mem_Iic.mpr (min_le_right _ _)⟩

private theorem measurable_fill (n : ℕ) : Measurable (fill (S := S) n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace S] in
private theorem observe_fill (fs : List (S → ℝ≥0∞)) (ω : ℕ → S) :
    observe fs (fill fs.length (frestrictLe fs.length ω)) = observe fs ω := by
  apply observe_congr
  intro i hi
  change ω (min i fs.length) = ω i
  rw [min_eq_left hi.le]

private theorem observe_transfer (fs : List (S → ℝ≥0∞)) (hfs : ∀ f ∈ fs, Measurable f)
    (q : S → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ ω : ℕ → S, observe fs ω * q (ω fs.length) ∂pathLaw K μ) =
      ∫⁻ x, transfer K fs.reverse q x ∂μ := by
  induction fs generalizing q with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, observe, transfer, one_mul]
    exact (lintegral_map (μ := pathLaw K μ) hq (measurable_pi_apply 0)).symm.trans
      (congrArg (fun ν : Measure S ↦ ∫⁻ x, q x ∂ν) (coord_zero K μ))
  | cons f fs ih =>
    have hf : Measurable f := hfs f (by simp)
    have hf' : ∀ g ∈ fs, Measurable g := fun g hg ↦ hfs g (by simp [hg])
    let n := fs.length
    let H := ↥(Finset.Iic n) → S
    let A : H → ℝ≥0∞ := fun z ↦ f (z ⟨n,Finset.mem_Iic.mpr le_rfl⟩) * observe fs (fill n z)
    have hA : Measurable A := (hf.comp (measurable_pi_apply _)).mul ((observe_meas fs hf').comp (measurable_fill n))
    have h_eval (ω : ℕ → S) : A (frestrictLe n ω) = f (ω n) * observe fs ω :=
      congrArg (f (ω n) * ·) (observe_fill fs ω)
    let t : S → ℝ≥0∞ := fun x ↦ f x * push K q x
    calc
      _ = ∫⁻ ω : ℕ → S, A (frestrictLe n ω) * q (ω (n+1)) ∂pathLaw K μ :=
        lintegral_congr fun ω ↦ by rw [h_eval]; rfl
      _ = ∫⁻ ω : ℕ → S, A (frestrictLe n ω) * push K q (ω n) ∂pathLaw K μ :=
        lintegral_past_next K μ n A hA q hq
      _ = ∫⁻ ω : ℕ → S, observe fs ω * t (ω fs.length) ∂pathLaw K μ :=
        lintegral_congr fun ω ↦ by rw [h_eval]; dsimp [t,n]; ac_rfl
      _ = ∫⁻ x, transfer K fs.reverse t x ∂μ := ih hf' t (hf.mul (measurable_push K hq))
      _ = _ := by rw [List.reverse_cons, transfer_append]; rfl

theorem observe_reversal (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
    (fs : List (S → ℝ≥0∞)) (hfs : ∀ f ∈ fs, Measurable f) :
    (∫⁻ ω, observe fs ω ∂pathLaw K μ) = ∫⁻ ω, observe fs.reverse ω ∂pathLaw K μ := by
  have hfs' : ∀ f ∈ fs.reverse, Measurable f := fun f hf ↦ hfs f (by simpa using hf)
  have h := observe_transfer K μ fs hfs (fun _ ↦ 1) measurable_const
  have h' := observe_transfer K μ fs.reverse hfs' (fun _ ↦ 1) measurable_const
  simp only [mul_one, List.reverse_reverse] at h h'
  exact h.trans ((transfer_reverse_one K μ hs fs hfs).symm.trans h'.symm)

omit [MeasurableSpace S] in
private theorem observe_ofFn {n : ℕ} (f : Fin n → S → ℝ≥0∞) (ω : ℕ → S) :
    observe (List.ofFn f) ω = ∏ i : Fin n, f i (ω i.rev) := by
  induction n with
  | zero => simp [observe]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.prod_univ_succ]
    simp only [observe, List.length_ofFn, Fin.rev_zero, Fin.val_last, Fin.rev_succ, Fin.val_castSucc]
    exact congrArg (f 0 (ω n) * ·) (ih (fun i ↦ f i.succ))

private theorem reverse_ofFn {A : Type*} {n : ℕ} (f : Fin n → A) :
    (List.ofFn f).reverse = List.ofFn (fun i ↦ f i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

theorem lintegral_prod_reverse (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
    {n : ℕ} (f : Fin n → S → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω : ℕ → S, ∏ i : Fin n, f i (ω i) ∂pathLaw K μ) =
      ∫⁻ ω : ℕ → S, ∏ i : Fin n, f i (ω i.rev) ∂pathLaw K μ := by
  have hmeas : ∀ g ∈ List.ofFn f, Measurable g := by
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact hf i
  have h := observe_reversal K μ hs (List.ofFn f) hmeas
  rw [reverse_ofFn f] at h
  simp_rw [observe_ofFn] at h
  refine (lintegral_congr fun ω ↦ ?_).trans h.symm
  exact (Equiv.prod_comp (M := ℝ≥0∞) (Fin.revPerm : Equiv.Perm (Fin n)) (fun i ↦ f i (ω i))).symm

/-- Every stationary finite coordinate vector has its exact time-reversed law. -/
theorem finite_history_reversal (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) (n : ℕ) :
    (pathLaw K μ).map (fun ω (i : Fin n) ↦ ω i) =
      (pathLaw K μ).map (fun ω (i : Fin n) ↦ ω i.rev) := by
  classical
  let L := pathLaw K μ
  let A : (ℕ → S) → Fin n → S := fun ω i ↦ ω i
  let B : (ℕ → S) → Fin n → S := fun ω i ↦ ω i.rev
  have mA : Measurable A := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have mB : Measurable B := Measurable.of_eval fun i ↦ measurable_pi_apply _
  change L.map A = L.map B
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi _ (by simp)
  rintro _ ⟨s,hsides,rfl⟩
  have ms : ∀ i, MeasurableSet (s i) := fun i ↦ hsides i (Set.mem_univ _)
  have msbox := MeasurableSet.univ_pi ms
  have hind (z : Fin n → S) :
      (Set.univ.pi s).indicator (1 : (Fin n → S) → ℝ≥0∞) z =
        ∏ i : Fin n, (s i).indicator (1 : S → ℝ≥0∞) (z i) := by
    simp [Set.indicator,Finset.prod_boole]
  have hbox : Measurable ((Set.univ.pi s).indicator (1 : (Fin n → S) → ℝ≥0∞)) :=
    measurable_const.indicator msbox
  have h := lintegral_prod_reverse K μ hs (fun i ↦ (s i).indicator (1 : S → ℝ≥0∞))
    (fun i ↦ measurable_const.indicator (ms i))
  rw [← lintegral_indicator_one msbox (μ := L.map A), ← lintegral_indicator_one msbox (μ := L.map B),
    lintegral_map hbox mA, lintegral_map hbox mB]
  simpa only [hind] using h

end QuenchedKV.PathKernel
end PartPathKernel

section PartErgodic
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BigOperators

namespace QuenchedKV.ErgodicTheory

variable {E : Type*} [MeasurableSpace E]

/-- Upper boundedness of the (unnormalized) Birkhoff sums on a single orbit. -/
private def boundedSums (T : E → E) (g : E → ℝ) : Set E :=
  {x | ∃ c : ℝ, ∀ n : ℕ, birkhoffSum T g n x ≤ c}

private theorem measurableSet_boundedSums {T : E → E} {g : E → ℝ}
    (hT : Measurable T) (hg : Measurable g) : MeasurableSet (boundedSums T g) := by
  have hset : boundedSums T g = {x | ∃ m : ℕ, ∀ n : ℕ, birkhoffSum T g n x ≤ (m : ℝ)} := by
    ext x
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨m, hm⟩ := exists_nat_ge c
      exact ⟨m, fun n ↦ (hc n).trans hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, hm⟩
  rw [hset]
  simp only [Set.ofPred_exists, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun n ↦
    measurableSet_le (measurable_birkhoffSum hT hg) measurable_const

omit [MeasurableSpace E] in
private theorem preimage_boundedSums (T : E → E) (g : E → ℝ) :
    T ⁻¹' boundedSums T g = boundedSums T g := by
  ext x
  change (∃ c : ℝ, ∀ n, birkhoffSum T g n (T x) ≤ c) ↔
    ∃ c : ℝ, ∀ n, birkhoffSum T g n x ≤ c
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨max 0 (g x + c), ?_⟩
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [birkhoffSum_succ_apply']
      exact (add_le_add_right (hc n) (g x)).trans (le_max_right _ _)
  · rintro ⟨c, hc⟩
    refine ⟨c - g x, fun n ↦ ?_⟩
    have hn := hc (n + 1)
    rw [birkhoffSum_succ_apply'] at hn
    linarith

/-- Hopf's maximal inequality and ergodicity bound all partial sums of a
negative-mean observable from above at almost every point. -/
private theorem ae_boundedSums_of_integral_neg {T : E → E} {μ : Measure E}
    [IsProbabilityMeasure μ] {g : E → ℝ} (hT : Ergodic T μ)
    (hm : Measurable g) (hg : Integrable g μ) (hi : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, x ∈ boundedSums T g := by
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem
    (measurableSet_boundedSums hT.measurable hm).nullMeasurableSet
    (by rw [preimage_boundedSums]) with good | bad
  · exact good
  · have hon : ∀ᵐ x ∂μ, x ∈ {x | 0 < birkhoffSumSup T g x} := by
      filter_upwards [bad] with x hx
      change 0 < ⨆ n, ((birkhoffSum T g n x : ℝ) : EReal)
      rw [lt_iSup_iff]
      by_contra! hall
      apply hx
      refine ⟨0, fun n ↦ ?_⟩
      exact_mod_cast hall n
    have hh := setIntegral_birkhoffSumSup_nonneg μ hT.toMeasurePreserving hg
    rw [Measure.restrict_eq_self_of_ae_mem hon] at hh
    exact (hi.not_ge hh).elim

private theorem ae_birkhoff_upper {T : E → E} {μ : Measure E}
    [IsProbabilityMeasure μ] {g : E → ℝ} (hT : Ergodic T μ)
    (hm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ b > (∫ y, g y ∂μ),
       ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T g n x < b := by
  have hrat (r : ℚ) : ∀ᵐ x ∂μ, (∫ y, g y ∂μ) < (r : ℝ) →
      x ∈ boundedSums T (fun z ↦ g z - r) := by
    by_cases hr : (∫ y, g y ∂μ) < (r : ℝ)
    · have hh : (∫ y, (g y - r) ∂μ) < 0 := by
        rw [integral_sub hg (integrable_const _)]
        simpa using sub_neg.mpr hr
      exact (ae_boundedSums_of_integral_neg hT (hm.sub measurable_const)
        (hg.sub (integrable_const _)) hh).mono (fun _ hx _ ↦ hx)
    · exact .of_forall fun _ hr' ↦ (hr hr').elim
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  intro b hb
  obtain ⟨r, hr, hrb⟩ := exists_rat_btwn hb
  obtain ⟨C, hC⟩ := hx r hr
  have htail : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) < b - r :=
    (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat C)).2 _ (sub_pos.mpr hrb)
  filter_upwards [htail, eventually_gt_atTop 0] with n hn hnpos
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hsum := hC n
  change birkhoffSum T (g - fun _ ↦ (r : ℝ)) n x ≤ C at hsum
  rw [birkhoffSum_sub_apply] at hsum
  simp only [birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  change (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, g (T^[k] x)) < b
  rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
  have := (div_lt_iff₀ hpos).mp hn
  linarith [mul_comm (n : ℝ) (r : ℝ), sub_mul b (r : ℝ) (n : ℝ)]

/-- The pointwise Birkhoff ergodic theorem for real L¹ observables and a
probability-preserving ergodic transformation. -/
theorem ae_birkhoff {T : E → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : E → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (∫ y, f y ∂μ)) := by
  let g := hf.aestronglyMeasurable.mk f
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g μ := hf.congr heq
  have havg : ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ T f n x = birkhoffAverage ℝ T g n x :=
    ae_all_iff.mpr fun n ↦
      hT.toMeasurePreserving.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ heq n
  rw [integral_congr_ae heq]
  filter_upwards [ae_birkhoff_upper hT hm hg, ae_birkhoff_upper hT hm.neg hg.neg, havg]
    with x hup hlo hx
  simp_rw [hx]
  apply tendsto_order.mpr
  refine ⟨?_, fun _ hb ↦ hup _ hb⟩
  intro a ha
  have ha' : (∫ y, -g y ∂μ) < -a := by
    rw [integral_neg]
    exact neg_lt_neg ha
  filter_upwards [hlo (-a) ha'] with n hn
  simpa only [birkhoffAverage_neg_apply, neg_lt_neg_iff] using hn

end QuenchedKV.ErgodicTheory

namespace QuenchedKV.ErgodicTheory

variable {E : Type*} [MeasurableSpace E]
variable (κ : (n : ℕ) → Kernel (↥(Finset.Iic n) → E) E) [∀ n, IsMarkovKernel (κ n)]

/-- A probability-one statement under the canonical mixture of trajectory
measures holds under the trajectory measure from almost every fixed start. -/
theorem trajectory_disintegration (μ : Measure E) {p : (ℕ → E) → Prop}
    (h : ∀ᵐ ω ∂Kernel.trajMeasure (X := fun _ ↦ E) μ κ, p ω) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ, p ω := by
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic 0) ↦ E)
  have hh : ∀ᵐ x ∂μ, ∀ᵐ ω ∂Kernel.traj (X := fun _ ↦ E) κ 0 (e.symm x), p ω :=
    ae_of_ae_map e.symm.measurable.aemeasurable
      (Measure.ae_ae_of_ae_comp (κ := Kernel.traj (X := fun _ ↦ E) κ 0)
        (μ := μ.map e.symm) h)
  filter_upwards [hh] with x hx
  change ∀ᵐ ω ∂(Kernel.traj (X := fun _ ↦ E) κ 0) ∘ₘ ((Measure.dirac x).map e.symm), p ω
  rw [Measure.map_dirac' e.symm.measurable]
  change ∀ᵐ ω ∂(Measure.dirac (e.symm x)).bind (Kernel.traj (X := fun _ ↦ E) κ 0), p ω
  rwa [Measure.dirac_bind (Kernel.measurable _)]

/-- Integrability under the trajectory mixture gives finite integrals under
almost every fixed-start trajectory measure. -/
theorem trajectory_integrable_disintegration (μ : Measure E) [IsProbabilityMeasure μ]
    {f : (ℕ → E) → ℝ} (h : Integrable f (Kernel.trajMeasure (X := fun _ ↦ E) μ κ)) :
    ∀ᵐ x ∂μ, Integrable f (Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ) := by
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic 0) ↦ E)
  have hh : ∀ᵐ x ∂μ, Integrable f (Kernel.traj (X := fun _ ↦ E) κ 0 (e.symm x)) :=
    ae_of_ae_map e.symm.measurable.aemeasurable
      (Measure.ae_integrable_of_integrable_comp (κ := Kernel.traj (X := fun _ ↦ E) κ 0)
        (μ := μ.map e.symm) h)
  filter_upwards [hh] with x hx
  change Integrable f ((Kernel.traj (X := fun _ ↦ E) κ 0) ∘ₘ ((Measure.dirac x).map e.symm))
  rw [Measure.map_dirac' e.symm.measurable]
  change Integrable f ((Measure.dirac (e.symm x)).bind (Kernel.traj (X := fun _ ↦ E) κ 0))
  rwa [Measure.dirac_bind (Kernel.measurable _)]

/-- The initial marginal of the canonical path measure. -/
theorem trajectory_initial_marginal (μ : Measure E) :
    (Kernel.trajMeasure (X := fun _ ↦ E) μ κ).map (fun ω : ℕ → E ↦ ω 0) = μ := by
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic 0) ↦ E)
  have hprefix :
      (Kernel.trajMeasure (X := fun _ ↦ E) μ κ).map (Preorder.frestrictLe (π := fun _ : ℕ ↦ E) 0) = μ.map e.symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hrep : (fun ω : ℕ → E ↦ ω 0) = e ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ E) 0 := rfl
  rw [hrep, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe _), hprefix,
    MeasurableEquiv.map_map_symm]

/-- Left shift by one observation. -/
def shift (ω : ℕ → E) (i : ℕ) : E := ω (i + 1)

omit [MeasurableSpace E] in
theorem shift_iterate (ω : ℕ → E) (n k : ℕ) :
    ((shift ^[n]) ω) k = ω (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((shift ^[n]) ω) (k + 1) = _
    rw [ih]
    congr 1
    omega

/-- Cesàro average along one path; the value at zero is immaterial. -/
noncomputable def pathAverage (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i)

omit [MeasurableSpace E] in
private theorem average_eq_birkhoff (f : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    birkhoffAverage ℝ shift (fun ξ : ℕ → E ↦ f (ξ 0)) n ω = pathAverage f n ω := by
  simp [birkhoffAverage, birkhoffSum, pathAverage, shift_iterate]

/-- Fixed-start pointwise ergodic averages under the precise trajectory law. -/
theorem ae_fixedStart_pathAverage (μ : Measure E) [IsProbabilityMeasure μ]
    (herg : Ergodic shift (Kernel.trajMeasure (X := fun _ ↦ E) μ κ)) {f : E → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ,
      Tendsto (fun n ↦ pathAverage f n ω) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have hinit : MeasurePreserving (fun ω : ℕ → E ↦ ω 0) (Kernel.trajMeasure (X := fun _ ↦ E) μ κ) μ :=
    ⟨measurable_pi_apply 0, trajectory_initial_marginal κ μ⟩
  have hi : Integrable (fun ω : ℕ → E ↦ f (ω 0)) (Kernel.trajMeasure (X := fun _ ↦ E) μ κ) :=
    hinit.integrable_comp_of_integrable hf
  have hmean : (∫ ω : ℕ → E, f (ω 0) ∂Kernel.trajMeasure (X := fun _ ↦ E) μ κ) = ∫ y, f y ∂μ := by
    have hfm : AEStronglyMeasurable f
        ((Kernel.trajMeasure (X := fun _ ↦ E) μ κ).map (fun ω : ℕ → E ↦ ω 0)) :=
      hinit.map_eq.symm ▸ hf.aestronglyMeasurable
    calc
      _ = ∫ y, f y ∂((Kernel.trajMeasure (X := fun _ ↦ E) μ κ).map
          (fun ω : ℕ → E ↦ ω 0)) := (integral_map hinit.measurable.aemeasurable hfm).symm
      _ = _ := by rw [hinit.map_eq]
  apply trajectory_disintegration κ μ
  simpa only [average_eq_birkhoff, hmean] using ae_birkhoff herg hi

/-- From bounded pointwise ergodic averages to the expected occupation
integral under almost every starting point. -/
theorem ae_fixedStart_expected_average (μ : Measure E) [IsProbabilityMeasure μ]
    (herg : Ergodic shift (Kernel.trajMeasure (X := fun _ ↦ E) μ κ)) {f : E → ℝ} (hm : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ ∫ ω, pathAverage f n ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall hb)
  filter_upwards [ae_fixedStart_pathAverage κ μ herg hi] with x hx
  have hmeas (n : ℕ) : Measurable (pathAverage f n) := by
    unfold pathAverage
    fun_prop (disch := assumption)
  have hbound (n : ℕ) (ω : ℕ → E) : ‖pathAverage f n ω‖ ≤ C := by
    rcases n with _ | n
    · simpa [pathAverage] using hC
    · have hsum : ‖∑ i ∈ Finset.range (n+1), f (ω i)‖ ≤ (n+1 : ℕ) * C := by
        calc
          _ ≤ ∑ i ∈ Finset.range (n+1), ‖f (ω i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range (n+1), C := Finset.sum_le_sum (fun i _ ↦ hb _)
          _ = _ := by simp
      have hpos : 0 < ((n+1 : ℕ) : ℝ) := by positivity
      rw [pathAverage, norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        ← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
      exact hsum
  have hlimit := tendsto_integral_of_dominated_convergence
    (μ := Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ) (fun _ ↦ C)
    (fun n ↦ (hmeas n).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ Filter.Eventually.of_forall (hbound n)) hx
  simpa using hlimit

/-- Almost every fixed-start orbit stays in any set of full stationary
measure at every integer time. -/
theorem ae_fixedStart_all_times (μ : Measure E) [IsProbabilityMeasure μ]
    (herg : Ergodic shift (Kernel.trajMeasure (X := fun _ ↦ E) μ κ))
    {p : E → Prop} (hp : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ,
      ∀ k : ℕ, p (ω k) := by
  apply trajectory_disintegration κ μ
  have hinit : MeasurePreserving (fun ω : ℕ → E ↦ ω 0)
      (Kernel.trajMeasure (X := fun _ ↦ E) μ κ) μ :=
    ⟨measurable_pi_apply 0, trajectory_initial_marginal κ μ⟩
  apply ae_all_iff.mpr
  intro k
  have h := (herg.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae
    (hinit.quasiMeasurePreserving.ae hp)
  simpa only [shift_iterate, zero_add] using h

/-- The expected occupation limit remains valid for observables that are
bounded and measurable only up to stationary null sets. -/
theorem ae_fixedStart_expected_average_ae_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (herg : Ergodic shift (Kernel.trajMeasure (X := fun _ ↦ E) μ κ)) {f : E → ℝ}
    (hm : AEStronglyMeasurable f μ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ C) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ ∫ ω, pathAverage f n ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  let g₀ := hm.mk f
  let g := fun z ↦ if ‖g₀ z‖ ≤ C then g₀ z else 0
  have hm₀ : Measurable g₀ := hm.stronglyMeasurable_mk.measurable
  have hgm : Measurable g := hm₀.ite (measurableSet_le hm₀.norm measurable_const) measurable_const
  have hgb : ∀ z, ‖g z‖ ≤ C := by
    intro z
    dsimp [g]
    split_ifs with h
    · exact h
    · simpa using hC
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hm.ae_eq_mk, hb] with z hz hbound
    change f z = g₀ z at hz
    change f z = if ‖g₀ z‖ ≤ C then g₀ z else 0
    rw [← hz, ite_eq_left hbound]
  filter_upwards [ae_fixedStart_all_times κ μ herg hfg,
    ae_fixedStart_expected_average κ μ herg hgm C hC hgb] with x heq hlim
  rw [integral_congr_ae hfg]
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro n
  apply integral_congr_ae
  filter_upwards [heq] with ω hω
  simp only [pathAverage, hω]

/-- The row second moment of an edge observable. -/
noncomputable def edgeBracket (K : Kernel E E) (d : E × E → ℝ) (x : E) : ℝ :=
  ∫ y, d (x,y) ^ 2 ∂K x

/-- The squared edge observable after the Lindeberg truncation. -/
noncomputable def edgeTail (d : E × E → ℝ) (c : ℝ) (z : E × E) : ℝ :=
  if c < |d z| then d z ^ 2 else 0

/-- Its one-step conditional expectation. -/
noncomputable def rowTail (K : Kernel E E) (d : E × E → ℝ) (c : ℝ) (x : E) : ℝ :=
  ∫ y, edgeTail d c (x,y) ∂K x

omit [MeasurableSpace E] in
private lemma edgeTail_bounds (d : E × E → ℝ) (c : ℝ) (z : E × E) :
    0 ≤ edgeTail d c z ∧ edgeTail d c z ≤ d z ^ 2 := by
  by_cases hz : c < |d z| <;> simp [edgeTail, hz, sq_nonneg]

private lemma measurable_edgeTail {d : E × E → ℝ} (hm : Measurable d) (c : ℝ) :
    Measurable (edgeTail d c) := by
  exact (hm.pow_const 2).ite
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)) measurable_const

private lemma integrable_rowMoment {μ : Measure E} [SFinite μ] {K : Kernel E E}
    [IsSFiniteKernel K] {g : E × E → ℝ} (hg : Integrable g (μ ⊗ₘ K)) (hn : ∀ z, 0 ≤ g z) :
    Integrable (fun x ↦ ∫ y, g (x,y) ∂K x) μ := by
  have h := ((Measure.integrable_compProd_iff hg.aestronglyMeasurable).mp hg).2
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using h

/-- The fixed-start predictable second-moment average converges almost surely
to the stationary edge second moment. Here the history kernels may be
specialized to those of the homogeneous chain with transition K. -/
theorem ae_fixedStart_edgeBracket (μ : Measure E) [IsProbabilityMeasure μ]
    (herg : Ergodic shift (Kernel.trajMeasure (X := fun _ ↦ E) μ κ))
    (K : Kernel E E) [IsMarkovKernel K] {d : E × E → ℝ}
    (hd : Integrable (fun z ↦ d z ^ 2) (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ,
      Tendsto (fun n ↦ pathAverage (edgeBracket K d) n ω) atTop
        (𝓝 (∫ z, d z ^ 2 ∂(μ ⊗ₘ K))) := by
  rw [Measure.integral_compProd hd]
  exact ae_fixedStart_pathAverage κ μ herg (integrable_rowMoment hd fun z ↦ sq_nonneg _)

private lemma integrable_edgeTail {μ : Measure E} [SFinite μ] {K : Kernel E E}
    [IsSFiniteKernel K] {d : E × E → ℝ} (hm : Measurable d)
    (hd : Integrable (fun z ↦ d z ^ 2) (μ ⊗ₘ K)) (c : ℝ) :
    Integrable (edgeTail d c) (μ ⊗ₘ K) := by
  apply hd.mono' (measurable_edgeTail hm c).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  simpa only [Real.norm_eq_abs, abs_of_nonneg (edgeTail_bounds d c z).1] using
    (edgeTail_bounds d c z).2

private lemma integral_rowTail_tendsto (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E E) [IsMarkovKernel K] {d : E × E → ℝ} (hm : Measurable d)
    (hd : Integrable (fun z ↦ d z ^ 2) (μ ⊗ₘ K)) :
    Tendsto (fun L : ℕ ↦ ∫ x, rowTail K d L x ∂μ) atTop (𝓝 0) := by
  have hc : ∀ z : E × E, Tendsto (fun L : ℕ ↦ edgeTail d L z) atTop (𝓝 0) := by
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |d z|] with L hL
    simp [edgeTail, not_lt.mpr hL]
  have hb (L : ℕ) : ∀ᵐ z ∂(μ ⊗ₘ K), ‖edgeTail d L z‖ ≤ d z ^ 2 := by
    apply Filter.Eventually.of_forall
    intro z
    simpa only [Real.norm_eq_abs, abs_of_nonneg (edgeTail_bounds d L z).1] using
      (edgeTail_bounds d L z).2
  have hh := tendsto_integral_of_dominated_convergence (μ := μ ⊗ₘ K)
    (fun z ↦ d z ^ 2) (fun L : ℕ ↦ (measurable_edgeTail hm L).aestronglyMeasurable)
    hd hb (Filter.Eventually.of_forall hc)
  have heq (L : ℕ) : (∫ x, rowTail K d L x ∂μ) = ∫ z, edgeTail d L z ∂(μ ⊗ₘ K) :=
    (Measure.integral_compProd (integrable_edgeTail hm hd (L : ℝ))).symm
  simpa only [heq, integral_zero] using hh

private lemma rowTail_antitone {K : Kernel E E} {d : E × E → ℝ} (hm : Measurable d)
    {x : E} (hi : Integrable (fun y ↦ d (x,y) ^ 2) (K x)) :
    Antitone (fun c ↦ rowTail K d c x) := by
  have hint (c : ℝ) : Integrable (fun y ↦ edgeTail d c (x,y)) (K x) := by
    apply hi.mono' ((measurable_edgeTail hm _).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    change ‖edgeTail d c (x,y)‖ ≤ d (x,y) ^ 2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (edgeTail_bounds d c (x,y)).1] using
      (edgeTail_bounds d c (x,y)).2
  intro a b hab
  apply integral_mono (hint b) (hint a)
  intro y
  by_cases h : b < |d (x,y)|
  · simp [edgeTail, h, lt_of_le_of_lt hab h]
  · exact (by simp [edgeTail, h] : edgeTail d b (x,y) = 0).le.trans
      (edgeTail_bounds d a (x,y)).1

/-- The conditional Lindeberg sum vanishes under almost every fixed start,
simultaneously for every real threshold sequence tending to positive infinity. -/
theorem ae_fixedStart_edgeLindeberg (μ : Measure E) [IsProbabilityMeasure μ]
    (herg : Ergodic shift (Kernel.trajMeasure (X := fun _ ↦ E) μ κ))
    (K : Kernel E E) [IsMarkovKernel K] {d : E × E → ℝ} (hm : Measurable d)
    (hd : Integrable (fun z ↦ d z ^ 2) (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂Kernel.trajMeasure (X := fun _ ↦ E) (Measure.dirac x) κ,
      ∀ (c : ℕ → ℝ), Tendsto c atTop atTop →
        Tendsto (fun n ↦ pathAverage (rowTail K d (c n)) n ω) atTop (𝓝 0) := by
  have hrows := ((Measure.integrable_compProd_iff hd.aestronglyMeasurable).mp hd).1
  have hL (L : ℕ) := ae_fixedStart_pathAverage κ μ herg
    (integrable_rowMoment (integrable_edgeTail hm hd (L : ℝ)) fun z ↦ (edgeTail_bounds d L z).1)
  filter_upwards [ae_all_iff.mpr hL, ae_fixedStart_all_times κ μ herg hrows] with x hx hgood
  filter_upwards [ae_all_iff.mpr hx, hgood] with ω hω hrow
  intro c hc
  have hnon (r : ℝ) (z : E) : 0 ≤ rowTail K d r z :=
    integral_nonneg fun y ↦ (edgeTail_bounds d r (z,y)).1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro n
    exact ha.trans_le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ hnon (c n) (ω i)))
  · intro b hb
    obtain ⟨L, hL'⟩ := ((integral_rowTail_tendsto μ K hm hd).eventually_lt_const hb).exists
    have hlim : Tendsto (fun n ↦ pathAverage (rowTail K d (L : ℝ)) n ω) atTop
        (𝓝 (∫ z, rowTail K d L z ∂μ)) := hω L
    filter_upwards [hlim.eventually_lt_const hL', hc.eventually_ge_atTop (L : ℝ)]
      with n hupper hcut
    apply lt_of_le_of_lt _ hupper
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
    exact Finset.sum_le_sum fun i _ ↦ rowTail_antitone hm (hrow i) hcut

end QuenchedKV.ErgodicTheory
end PartErgodic

section PartScalarBridge
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology BigOperators

namespace QuenchedKV.ScalarBridge

open FixedStartKVTarget ErgodicTheory

variable {E : Type*} [MeasurableSpace E]
variable (K : Kernel E E) [IsMarkovKernel K]

def edgeValue (d : E × E → ℝ) (i : ℕ) (ω : ℕ → E) : ℝ := d (ω i, ω (i+1))

theorem adapted_edgeValue {d : E × E → ℝ} (hd : Measurable d) (i : ℕ) :
    StronglyMeasurable[Filtration.piLE (i+1)] (edgeValue d i) := by
  have ev (j : ℕ) (hj : j ≤ i+1) :
      Measurable[Filtration.piLE (i+1)] (fun ω : ℕ → E ↦ ω j) := by
    change Measurable[MeasurableSpace.pi.comap (Preorder.restrictLe (i + 1))]
      (fun ω : ℕ → E ↦ ω j)
    exact (measurable_pi_apply (X := fun _ : Set.Iic (i+1) ↦ E) ⟨j, hj⟩).comp
      (comap_measurable _)
  exact (hd.comp ((ev i (Nat.le_succ i)).prodMk (ev (i+1) le_rfl))).stronglyMeasurable

noncomputable def weightedTail (d : E × E → ℝ) (a ε : ℝ) : E × E → ℝ :=
  {z | ε < |a * d z|}.indicator (fun z ↦ (a * d z)^2)

theorem measurable_weightedTail {d : E × E → ℝ} (hd : Measurable d) (a ε : ℝ) :
    Measurable (weightedTail d a ε) := by
  apply ((hd.const_mul a).pow_const 2).indicator
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hd.const_mul a))

/-- Deterministic weights give a triangular array of the actual edge increments
under the fixed-start chain law. -/
noncomputable def weightedArray (x : E) (d : E × E → ℝ) (w : ℕ → ℕ → ℝ)
    (hd : Measurable d) (h2 : ∀ i, MemLp (edgeValue d i) 2 (fixedStartLaw K x))
    (h0 : ∀ i, ∀ᵐ ω ∂fixedStartLaw K x, (∫ y, d (ω i,y) ∂K (ω i)) = 0) :
    AlphaRAR.MartDiffArray (fixedStartLaw K x) where
  𝓕 := fun _ ↦ Filtration.piLE
  d n i ω := w n i * edgeValue d i ω
  k := id
  memLp n i := (h2 i).const_mul (w n i)
  mgdiff n i := by
    have hc := PathKernel.condExp_edge K (Measure.dirac x) i d hd
      ((h2 i).integrable (by norm_num))
    filter_upwards [AlphaRAR.condExp_const_mul (P := fixedStartLaw K x) (m := Filtration.piLE i)
      (w n i) (edgeValue d i), hc, h0 i] with ω hs hr hz
    exact hs.trans (by rw [show (fixedStartLaw K x)[edgeValue d i | Filtration.piLE i] ω =
      (∫ y, d (ω i,y) ∂K (ω i)) from hr, hz, mul_zero]; rfl)
  adapted n i := (adapted_edgeValue hd i).const_mul (w n i)

/-- Weighted projection CLT stated directly using the kernel's row integrals.
The variance and Lindeberg hypotheses can be verified on individual trajectories. -/
theorem weighted_edge_clt (x : E) (d : E × E → ℝ) (w : ℕ → ℕ → ℝ)
    (hd : Measurable d) (h2 : ∀ i, MemLp (edgeValue d i) 2 (fixedStartLaw K x))
    (h0 : ∀ i, ∀ᵐ ω ∂fixedStartLaw K x, (∫ y, d (ω i,y) ∂K (ω i)) = 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hV : ∀ᵐ ω ∂fixedStartLaw K x, Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n, (w n i)^2 * edgeBracket K d (ω i)) atTop (𝓝 s))
    (hL : ∀ ε > 0, ∀ᵐ ω ∂fixedStartLaw K x, Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n, ∫ y, weightedTail d (w n i) ε (ω i,y) ∂K (ω i))
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (ω : ℕ → E) ↦ ∑ i ∈ Finset.range n, w n i * edgeValue d i ω) atTop id
      (fun _ ↦ fixedStartLaw K x) (gaussianReal 0 s.toNNReal) := by
  let A := weightedArray K x d w hd h2 h0
  change TendstoInDistribution A.rowSum atTop id (fun _ ↦ fixedStartLaw K x) _
  apply A.mart_clt hs HasLaw.id
  · apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (A.stronglyMeasurable_predVar n).aestronglyMeasurable)
    have cv (n i : ℕ) : A.condVar n i =ᵐ[fixedStartLaw K x] fun ω ↦
        (w n i)^2 * edgeBracket K d (ω i) := by
      have hc := PathKernel.condExp_edge K (Measure.dirac x) i (fun z ↦ (w n i * d z)^2)
        ((hd.const_mul _).pow_const 2) (A.integrable_sq n i)
      filter_upwards [hc] with ω hω
      apply hω.trans
      simp only [mul_pow, edgeBracket, integral_const_mul]
    filter_upwards [ae_all_iff.mpr (fun n ↦ ae_all_iff.mpr (cv n)), hV] with ω hc hv
    apply hv.congr
    intro n
    exact Finset.sum_congr rfl (fun i _ ↦ (hc n i).symm)
  · intro ε hε
    apply tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (A.stronglyMeasurable_lindeberg n ε).aestronglyMeasurable)
    have cl (n i : ℕ) :
        (fixedStartLaw K x)[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω)^2) |
          Filtration.piLE i] =ᵐ[fixedStartLaw K x] fun ω ↦
          ∫ y, weightedTail d (w n i) ε (ω i,y) ∂K (ω i) := by
      have he : {ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω)^2) =
          fun ω ↦ weightedTail d (w n i) ε (ω i, ω (i+1)) := by
        funext ω
        change _ = {z : E × E | ε < |w n i * d z|}.indicator
          (fun z ↦ (w n i * d z)^2) (ω i, ω (i+1))
        by_cases h : ε < |A.d n i ω|
        · rw [Set.indicator_of_mem (show ω ∈ _ from h),
              Set.indicator_of_mem (show (ω i,ω (i+1)) ∈ _ from h)]
          rfl
        · rw [Set.indicator_of_notMem (show ω ∉ _ from h),
              Set.indicator_of_notMem (show (ω i,ω (i+1)) ∉ _ from h)]
      rw [he]
      apply PathKernel.condExp_edge K (Measure.dirac x) i (weightedTail d (w n i) ε)
        (measurable_weightedTail hd _ _)
      rw [← he]
      exact (A.integrable_sq n i).indicator (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (A.measurable_d n i)))
    filter_upwards [ae_all_iff.mpr (fun n ↦ ae_all_iff.mpr (cl n)), hL ε hε] with ω hc hv
    apply hv.congr
    intro n
    exact Finset.sum_congr rfl (fun i _ ↦ (hc n i).symm)

omit [MeasurableSpace E] in
private lemma tail_nonnegative (d : E × E → ℝ) (c : ℝ) (z : E × E) : 0 ≤ edgeTail d c z := by
  by_cases h : c < |d z| <;> simp [edgeTail, h, sq_nonneg]

omit [MeasurableSpace E] in
private lemma weightedTail_nonnegative (d : E × E → ℝ) (a ε : ℝ) (z : E × E) :
    0 ≤ weightedTail d a ε z := by
  exact Set.indicator_nonneg (fun z _ ↦ sq_nonneg (a * d z)) _

omit [MeasurableSpace E] in
private lemma weightedTail_le (d : E × E → ℝ) {a b ε : ℝ} (hb : 0 < b)
    (hab : |a| ≤ b) (z : E × E) : weightedTail d a ε z ≤ b^2 * edgeTail d (ε/b) z := by
  by_cases hz : ε < |a * d z|
  · have ht : ε / b < |d z| := by
      apply (div_lt_iff₀ hb).mpr
      rw [abs_mul] at hz
      exact hz.trans_le <| (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_eq (mul_comm ..)
    have hs : a^2 ≤ b^2 := by
      calc
        a^2 = |a|^2 := (sq_abs a).symm
        _ ≤ b^2 := pow_le_pow_left₀ (abs_nonneg a) hab 2
    rw [weightedTail, Set.indicator_of_mem (show z ∈ _ from hz), mul_pow]
    simpa only [edgeTail, ht, ↓reduceIte] using mul_le_mul_of_nonneg_right hs (sq_nonneg (d z))
  · rw [weightedTail, Set.indicator_of_notMem (show z ∉ _ from hz)]
    exact mul_nonneg (sq_nonneg _) (tail_nonnegative d _ z)

omit [IsMarkovKernel K] in
private lemma integral_weightedTail_le (d : E × E → ℝ) (hd : Measurable d)
    {a b ε : ℝ} (hb : 0 < b) (hab : |a| ≤ b) {z : E}
    (hi : Integrable (fun y ↦ d (z,y)^2) (K z)) :
    (∫ y, weightedTail d a ε (z,y) ∂K z) ≤ b^2 * rowTail K d (ε/b) z := by
  have ht : Integrable (fun y ↦ edgeTail d (ε/b) (z,y)) (K z) := by
    have hm : Measurable (fun y : E ↦ d (z,y)) :=
      hd.comp (measurable_const.prodMk measurable_id)
    apply hi.mono'
      (((hm.pow_const 2).ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm))
        measurable_const).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro y
    change ‖edgeTail d (ε/b) (z,y)‖ ≤ d (z,y)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonnegative ..)]
    by_cases hy : ε/b < |d (z,y)| <;> simp [edgeTail, hy, sq_nonneg]
  rw [rowTail, ← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall (fun y ↦ weightedTail_nonnegative d a ε (z,y)))
    (ht.const_mul _)
  exact .of_forall (fun y ↦ weightedTail_le d hb hab (z,y))

/-- A single stationary full-measure set works for *all* deterministic bounded
weights at the central-limit scale. Only their limiting quadratic bracket
remains to be identified for each choice of weights. -/
theorem ae_weighted_edge_clt (π : Measure E) [IsProbabilityMeasure π]
    (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z ^ 2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, ∀ (w : ℕ → ℕ → ℝ) (C : ℝ), 0 < C →
      (∀ n > 0, ∀ i < n, |w n i| ≤ C / Real.sqrt n) →
      ∀ s : ℝ, 0 ≤ s →
      (∀ᵐ ω ∂fixedStartLaw K x, Tendsto
        (fun n ↦ ∑ i ∈ Finset.range n, (w n i)^2 * edgeBracket K d (ω i)) atTop (𝓝 s)) →
      TendstoInDistribution
        (fun n (ω : ℕ → E) ↦ ∑ i ∈ Finset.range n, w n i * edgeValue d i ω) atTop id
        (fun _ ↦ fixedStartLaw K x) (gaussianReal 0 s.toNNReal) := by
  have hmem (i : ℕ) : ∀ᵐ x ∂π, MemLp (edgeValue d i) 2 (fixedStartLaw K x) := by
    have hp : MeasurePreserving (fun ω : ℕ → E ↦ (ω i,ω (i+1))) (pathLaw K π) (π ⊗ₘ K) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)), PathKernel.edge_stationary K π hinv i⟩
    have hi : Integrable (fun ω ↦ edgeValue d i ω ^ 2) (pathLaw K π) :=
      hp.integrable_comp_of_integrable hd2
    filter_upwards [trajectory_integrable_disintegration (historyKernel K) π hi] with x hx
    exact (memLp_two_iff_integrable_sq (hd.comp hp.measurable).aestronglyMeasurable).mpr hx
  have hrows := ((Measure.integrable_compProd_iff hd2.aestronglyMeasurable).mp hd2).1
  filter_upwards [ae_all_iff.mpr hmem, ae_fixedStart_all_times (historyKernel K) π herg hc,
    ae_fixedStart_all_times (historyKernel K) π herg hrows,
    ae_fixedStart_edgeLindeberg (historyKernel K) π herg K hd hd2] with x hx h0 hi hL
  intro w C hC hw s hs hV
  apply weighted_edge_clt K x d w hd hx (fun i ↦ h0.mono (fun _ hh ↦ hh i)) hs hV
  intro ε hε
  filter_upwards [hi, hL] with ω hr hl
  let cutoff (n : ℕ) : ℝ := ε / (C / Real.sqrt n)
  have ht : Tendsto cutoff atTop atTop := by
    have h : Tendsto (fun n : ℕ ↦ (ε/C) * Real.sqrt n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (div_pos hε hC)).mpr
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    convert h using 1
    funext n
    simp [cutoff, div_eq_mul_inv, mul_comm, mul_assoc]
  have hz := (hl cutoff ht).const_mul (C^2)
  rw [mul_zero] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact .of_forall (fun n ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦
      weightedTail_nonnegative d _ _ (ω i,y))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hb : 0 < C / Real.sqrt n := div_pos hC (Real.sqrt_pos.mpr hn')
    calc
      (∑ i ∈ Finset.range n, ∫ y, weightedTail d (w n i) ε (ω i,y) ∂K (ω i))
          ≤ ∑ i ∈ Finset.range n, (C / Real.sqrt n)^2 * rowTail K d (cutoff n) (ω i) :=
        Finset.sum_le_sum fun i hi ↦ integral_weightedTail_le K d hd hb
          (hw n hn i (Finset.mem_range.mp hi)) (hr i)
      _ = C^2 * pathAverage (rowTail K d (cutoff n)) n ω := by
        rw [← Finset.mul_sum, div_pow, Real.sq_sqrt hn'.le]
        simp only [pathAverage, div_eq_mul_inv, mul_assoc]

/-- Scalar quenched CLT for a genuine square-integrable row-centered edge
observable, with the variance determined by the stationary edge law. -/
theorem ae_edge_sum_clt (π : Measure E) [IsProbabilityMeasure π]
    (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z ^ 2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, edgeValue d i ω)
      atTop id (fun _ ↦ fixedStartLaw K x)
      (gaussianReal 0 (∫ z, d z ^ 2 ∂(π ⊗ₘ K)).toNNReal) := by
  filter_upwards [ae_weighted_edge_clt K π hinv herg d hd hd2 hc,
    ae_fixedStart_edgeBracket (historyKernel K) π herg K hd2] with x hw hbr
  have hb : ∀ (n : ℕ), 0 < n → ∀ i < n, |(Real.sqrt n)⁻¹| ≤ 1 / Real.sqrt n := by
    intro n _ i _
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), one_div]
  have h := hw (fun n _ ↦ (Real.sqrt n)⁻¹) 1 zero_lt_one hb _
    (integral_nonneg fun z ↦ sq_nonneg (d z)) (by
      filter_upwards [hbr] with ω hω
      convert hω using 1
      funext n
      rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rfl)
  simpa only [← Finset.mul_sum] using h

end QuenchedKV.ScalarBridge
end PartScalarBridge

section PartJ1Transfer
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction

namespace FixedStartKVTarget

noncomputable def gridPoint (n i : ℕ) : Time :=
  ⟨(min i (n + 1) : ℝ) / (n + 1 : ℝ), by positivity, by
    apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    exact_mod_cast min_le_right i (n + 1)⟩

noncomputable def gridIncrements (n : ℕ) (p : Path) (i : ℕ) : ℝ :=
  p (gridPoint n i) - p (gridPoint n (i - 1))

/-- Sampling a continuous path at the left grid endpoint, including its terminal value. -/
noncomputable def samplePath (n : ℕ) (p : Path) : CadlagPath :=
  ⟨fun t ↦ p (gridPoint n 0) + Real.sqrt (n + 1) *
      stepRaw id (n + 1) (gridIncrements n p) t,
    IsCadlag.const.add (IsCadlag.const.mul (isCadlag_stepRaw id (n + 1) _))⟩

lemma samplePath_eval (n : ℕ) (p : Path) (t : Time) :
    (samplePath n p).val t = p (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊) := by
  change p (gridPoint n 0) + Real.sqrt (n + 1) *
    stepRaw id (n + 1) (gridIncrements n p) t = _
  rw [stepRaw_eq_floor_sum]
  have hs : Real.sqrt (n + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Nat.cast_add, Nat.cast_one] at *
  rw [mul_inv_cancel_left₀ hs]
  simp only [partialSum, gridIncrements, id_eq, Nat.add_sub_cancel]
  rw [Finset.sum_range_sub (fun i ↦ p (gridPoint n i))]
  ring

lemma gridPoint_close (n : ℕ) (t : Time) :
    dist (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊) t < 1 / (n + 1 : ℝ) := by
  have hm : (0 : ℝ) < n + 1 := by positivity
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * (t : ℝ) := mul_nonneg (by positivity) t.property.1
  have hfloor : ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ ≤ n + 1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) t.property.2)
  have hle := Nat.floor_le hnonneg
  have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (t : ℝ))
  change |(min ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ (n + 1) : ℝ) /
    (n + 1 : ℝ) - (t : ℝ)| < _
  rw [min_eq_left (show (⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ n + 1 by
    exact_mod_cast hfloor)]
  have hdiv : (⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n + 1 : ℝ) ≤ (t : ℝ) := by
    apply (div_le_iff₀ hm).mpr
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hle
  rw [abs_of_nonpos (sub_nonpos.mpr hdiv)]
  apply (lt_div_iff₀ hm).mpr
  field_simp
  simp only [Nat.cast_add, Nat.cast_one] at *
  nlinarith

lemma samplePath_uniform_near (p : Path) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (q : Path) (n : ℕ), dist q p < δ → N ≤ n →
      ∀ t : Time, |(samplePath n q).val t - p t| < ε := by
  have hu : UniformContinuous (p : Time → ℝ) :=
    CompactSpace.uniformContinuous_of_continuous p.continuous
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨ε / 2, by positivity, N, ?_⟩
  intro q n hq hn t
  rw [samplePath_eval]
  have hmesh : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hn 1
  have hg : dist (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊) t < r :=
    (gridPoint_close n t).trans_le hmesh |>.trans hN
  have hp := hmod hg
  have hqp : dist (q (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊))
      (p (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊)) < ε / 2 :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hq
  have ht := (dist_triangle
    (q (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊))
    (p (gridPoint n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊)) (p t)).trans_lt
      (add_lt_add hqp hp)
  simpa [Real.dist_eq] using ht

lemma continuous_samplePath (n : ℕ) : Continuous (samplePath n) := by
  apply continuous_def.mpr
  intro U hU
  change j1IsOpen U at hU
  apply Metric.isOpen_iff.mpr
  intro p hp
  obtain ⟨ε, hε, hεU⟩ := hU (samplePath n p) hp
  refine ⟨ε, hε, ?_⟩
  intro q hq
  apply hεU
  refine ⟨OrderIso.refl Time, ?_⟩
  intro t
  constructor
  · simpa using hε
  · simp only [OrderIso.refl_apply, samplePath_eval]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hq

noncomputable def extendedSample (z : Path × ℕ∞) : CadlagPath :=
  ENat.recTopCoe (continuousToCadlag z.1) (fun n ↦ samplePath n z.1) z.2

@[simp] lemma extendedSample_top (p : Path) :
    extendedSample (p, ⊤) = continuousToCadlag p := rfl

@[simp] lemma extendedSample_nat (p : Path) (n : ℕ) :
    extendedSample (p, (n : ℕ∞)) = samplePath n p := rfl

/-- Sampling extends jointly continuously to the infinite-grid endpoint. -/
lemma continuous_extendedSample : Continuous extendedSample := by
  apply continuous_def.mpr
  intro U hU
  have hUj : j1IsOpen U := hU
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p, k⟩ hp
  induction k using ENat.recTopCoe with
  | top =>
    obtain ⟨ε, hε, hεU⟩ := hUj (continuousToCadlag p) hp
    obtain ⟨δ, hδ, N, hN⟩ := samplePath_uniform_near p hε
    refine mem_nhds_prod_iff.mpr ⟨Metric.ball p (min δ ε),
      Metric.ball_mem_nhds _ (lt_min hδ hε), Set.Ioi (N : ℕ∞),
      isOpen_Ioi.mem_nhds (by simp), ?_⟩
    rintro ⟨q, l⟩ ⟨hq, hl⟩
    have hqd : dist q p < δ := (Metric.mem_ball.mp hq).trans_le (min_le_left _ _)
    have hqe : dist q p < ε := (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
    apply hεU
    refine ⟨OrderIso.refl Time, ?_⟩
    intro t
    constructor
    · simpa using hε
    · induction l using ENat.recTopCoe with
      | top =>
        exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hqe
      | coe n =>
        have hln : (N : ℕ∞) < (n : ℕ∞) := hl
        have hn : N ≤ n := (by exact_mod_cast hln : N < n).le
        exact hN q n hqd hn t
  | coe n =>
    have hpre : (samplePath n) ⁻¹' U ∈ 𝓝 p :=
      (continuous_samplePath n).continuousAt (hU.mem_nhds hp)
    refine mem_nhds_prod_iff.mpr ⟨(samplePath n) ⁻¹' U, hpre, {(n : ℕ∞)}, ?_, ?_⟩
    · rw [ENat.nhds_natCast]
      simp
    · rintro ⟨q, l⟩ ⟨hq, hl⟩
      have hl' : l = (n : ℕ∞) := hl
      subst l
      exact hq

local instance : BorelSpace ℕ∞ := by
  constructor
  change (⊤ : MeasurableSpace ℕ∞) = borel ℕ∞
  exact borel_eq_top_of_countable.symm

/-- A full functional weak-convergence transfer, obtained from continuity of
sampling at the compactified index. No tightness or convergence premise about the
step paths is assumed. -/
theorem sampled_converges {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : ℕ → Ω → Path) (Z : Ω' → Path)
    (hXm : ∀ n, Measurable (X n)) (hZm : Measurable Z)
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ω ↦ samplePath n (X n ω)) atTop
      (fun ω ↦ continuousToCadlag (Z ω)) (fun _ ↦ P) P' := by
  let μn : ℕ → ProbabilityMeasure Path := fun n ↦ ⟨P.map (X n), inferInstance⟩
  let μ : ProbabilityMeasure Path := ⟨P'.map Z, inferInstance⟩
  let νn : ℕ → ProbabilityMeasure ℕ∞ := fun n ↦ ⟨Measure.dirac (n : ℕ∞), inferInstance⟩
  let ν : ProbabilityMeasure ℕ∞ := ⟨Measure.dirac ⊤, inferInstance⟩
  have hμ : Tendsto μn atTop (𝓝 μ) := hX.tendsto
  have hν : Tendsto νn atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    simp only [νn, ν, ProbabilityMeasure.coe_mk, integral_dirac]
    exact F.continuous.tendsto _ |>.comp ENat.tendsto_natCast_nhds_top
  have hprod : Tendsto (fun n ↦ (μn n).prod (νn n)) atTop (𝓝 (μ.prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hν)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
    continuous_extendedSample
  have hseq (n : ℕ) : ((μn n).prod (νn n)).map extendedSample =
      (⟨P.map (fun ω ↦ samplePath n (X n ω)), inferInstance⟩ : ProbabilityMeasure CadlagPath) := by
    apply Subtype.ext
    change (((P.map (X n)).prod (Measure.dirac (n : ℕ∞))).map extendedSample) = _
    rw [Measure.prod_dirac, Measure.map_map continuous_extendedSample.measurable (by fun_prop)]
    rw [Measure.map_map (continuous_extendedSample.measurable.comp (by fun_prop)) (hXm n)]
    rfl
  have hlim : (μ.prod ν).map extendedSample =
      (⟨P'.map (fun ω ↦ continuousToCadlag (Z ω)), inferInstance⟩ : ProbabilityMeasure CadlagPath) := by
    apply Subtype.ext
    change (((P'.map Z).prod (Measure.dirac (⊤ : ℕ∞))).map extendedSample) = _
    rw [Measure.prod_dirac, Measure.map_map continuous_extendedSample.measurable (by fun_prop)]
    rw [Measure.map_map (continuous_extendedSample.measurable.comp (by fun_prop)) hZm]
    rfl
  refine ⟨fun n ↦ ((continuous_samplePath n).measurable.comp (hXm n)).aemeasurable,
    (continuous_continuousToCadlag.measurable.comp hZm).aemeasurable, ?_⟩
  simpa only [hseq, hlim] using hmap

variable {S : Type*} [MeasurableSpace S]

/-- The interpolant with the same time-one initialization as the theorem. -/
noncomputable def polygonalOne (f : S → ℝ) (n : ℕ) (ω : ℕ → S) : Path :=
  polygonal f n (fun i ↦ ω (i + 1))

lemma measurable_polygonalOne {f : S → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (polygonalOne f n) :=
  (measurable_polygonal hf n).comp (by fun_prop)

omit [MeasurableSpace S] in
lemma polygonal_grid_value (f : S → ℝ) (n k : ℕ) (hk : k ≤ n + 1) (ω : ℕ → S) :
    polygonal f (n + 1) ω (gridPoint n k) =
      (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * partialSum f k ω := by
  classical
  have hm : (n + 1 : ℝ) ≠ 0 := by positivity
  have hkr : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
  have hfilter : (Finset.range (n + 1)).filter (fun i ↦ i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hramp (i : ℕ) : max (0 : ℝ) (min 1 ((k : ℝ) - i)) = if i < k then 1 else 0 := by
    by_cases hi : i < k
    · have hir : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      rw [ite_eq_left hi, min_eq_left (by linarith), max_eq_right (by norm_num)]
    · have hir : (k : ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_gt hi
      rw [ite_eq_right hi, min_eq_right (by linarith), max_eq_left (by linarith)]
  change (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
    ∑ i ∈ Finset.range (n + 1), f (ω i) *
      max 0 (min 1 ((((n + 1 : ℕ) : ℝ) * (min (k : ℝ) (n + 1) / (n + 1)) - i))) = _
  simp only [min_eq_left hkr, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hm]
  simp_rw [hramp, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hfilter]
  rfl

omit [MeasurableSpace S] in
/-- Sampling the correctly indexed polygonal path gives exactly the theorem's step path. -/
lemma sample_polygonalOne (f : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    samplePath n (polygonalOne f (n + 1) ω) = stepPath f (n + 1) ω := by
  apply Subtype.ext
  funext t
  rw [samplePath_eval]
  have hk : ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ ≤ n + 1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) t.property.2)
  unfold polygonalOne
  rw [polygonal_grid_value f n _ hk]
  exact (stepRaw_eq_floor_sum f (n + 1) ω t).symm

/-- The exact polygonal-to-J1 bridge for the theorem, with f(X_1),...,f(X_n)
in both encodings and with the complete sequence of sample sizes. -/
theorem polygonalOne_to_step {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure (ℕ → S)) [IsProbabilityMeasure P]
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (f : S → ℝ) (hf : Measurable f) (Z : Ω' → Path) (hZm : Measurable Z)
    (hpoly : TendstoInDistribution (polygonalOne f) atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution (stepPath f) atTop
      (fun ω ↦ continuousToCadlag (Z ω)) (fun _ ↦ P) P' := by
  have hshift : TendstoInDistribution (fun n ↦ polygonalOne f (n + 1)) atTop
      Z (fun _ ↦ P) P' :=
    ⟨fun n ↦ (measurable_polygonalOne hf (n + 1)).aemeasurable,
      hpoly.aemeasurable_limit, hpoly.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hs := sampled_converges P P' (fun n ↦ polygonalOne f (n + 1)) Z
    (fun n ↦ measurable_polygonalOne hf (n + 1)) hZm hshift
  have hstep : TendstoInDistribution (fun n ↦ stepPath f (n + 1)) atTop
      (fun ω ↦ continuousToCadlag (Z ω)) (fun _ ↦ P) P' := by
    simpa only [sample_polygonalOne] using hs
  refine ⟨fun n ↦ (measurable_stepPath hf n).aemeasurable,
    (continuous_continuousToCadlag.measurable.comp hZm).aemeasurable, ?_⟩
  exact (tendsto_add_atTop_iff_nat 1).mp hstep.tendsto

end FixedStartKVTarget
end PartJ1Transfer

section PartPerturbation
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

namespace QuenchedKV.Perturbation
universe u

/-- Summation by parts for a decreasing collection of interpolation weights. -/
private lemma sum_by_parts (s w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (s (i+1) - s i) * w i) =
      (∑ i ∈ Finset.range n, s (i+1) * (w i - w (i+1))) + s n*w n - s 0*w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

private lemma weighted_sum_bound (s w : ℕ → ℝ) (n : ℕ) {B : ℝ} (hs : s 0 = 0)
    (hn : w n = 0) (hm : Antitone w) (hu : w 0 ≤ 1)
    (hB : ∀ k ≤ n, |s k| ≤ B) :
    |∑ i ∈ Finset.range n, (s (i+1) - s i) * w i| ≤ B := by
  have hpos : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  rw [sum_by_parts s w n, hs, hn, mul_zero, zero_mul, add_zero, sub_zero]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |s (i+1)*(w i - w (i+1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, B * (w i - w (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hmon : 0 ≤ w i - w (i+1) := sub_nonneg.mpr (hm i.le_succ)
      rw [abs_mul, abs_of_nonneg hmon]
      exact mul_le_mul_of_nonneg_right (hB _ (Finset.mem_range.mp hi)) hmon
    _ = B * (w 0 - w n) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ B := by simpa only [hn, sub_zero] using mul_le_of_le_one_right hpos hu

/-- The uniform distance between two polygonal paths is at most the
maximum difference between their normalized partial sums at common grid points. -/
theorem polygonal_grid_bound {S T : Type*} (a : S → ℝ) (b : T → ℝ) (x : ℕ → S) (y : ℕ → T)
    (n : ℕ) {B : ℝ} (hB : ∀ k ≤ n, |partialSum a k x - partialSum b k y| ≤ B) :
    ‖polygonal a n x - polygonal b n y‖ ≤ (Real.sqrt n)⁻¹ * B := by
  have hBnonneg : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  apply (ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hBnonneg)).mpr
  intro t
  let w (i : ℕ) := max 0 (min 1 ((n : ℝ)*(t : ℝ) - i))
  let s (k : ℕ) := partialSum a k x - partialSum b k y
  have hwn : w n = 0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans (sub_nonpos.mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg n) t.property.2))
  have hwm : Antitone w := by
    intro i j hij
    exact max_le_max le_rfl (min_le_min le_rfl
      (sub_le_sub_left (by exact_mod_cast hij) _))
  have hw0 : w 0 ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hstep (i : ℕ) : s (i+1)-s i = a (x i) - b (y i) := by
    simp only [s, partialSum, Finset.sum_range_succ]
    ring
  change ‖(Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, a (x i) * w i) -
        (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, b (y i) * w i)‖ ≤ _
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
  simp_rw [← sub_mul, ← hstep]
  exact weighted_sum_bound s w n (by simp [s, partialSum]) hwn hwm hw0 hB

/-- The same deterministic comparison for right-continuous grid-constant paths. -/
theorem stepPath_grid_bound {S T : Type*} (a : S → ℝ) (b : T → ℝ) (x : ℕ → S) (y : ℕ → T)
    (n : ℕ) {B : ℝ} (hB : ∀ k ≤ n,
      |partialSum a k (fun i ↦ x (i+1)) - partialSum b k (fun i ↦ y (i+1))| ≤ B) (t : Time) :
    |(stepPath a n x).val t - (stepPath b n y).val t| ≤ (Real.sqrt n)⁻¹ * B := by
  change |stepRaw a n x t - stepRaw b n y t| ≤ _
  rw [stepRaw_eq_floor_sum, stepRaw_eq_floor_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hB _ (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg n) t.property.2))) (inv_nonneg.2 (Real.sqrt_nonneg _))

lemma eventual_sqrt_max (s : ℕ → ℝ)
    (hs : Tendsto (fun n ↦ |s n| / Real.sqrt n) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |s k| ≤ ε * Real.sqrt n := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hs.eventually_lt_const hε).and (eventually_gt_atTop 0))
  let B := ∑ i ∈ Finset.range N, |s i|
  have hdiv : Tendsto (fun n : ℕ ↦ ε * Real.sqrt n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).mpr (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hdiv.eventually_ge_atTop B] with n hn k hk
  by_cases hkn : N ≤ k
  · have hkpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast (hN k hkn).2)
    exact ((div_lt_iff₀ hkpos).mp (hN k hkn).1).le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hk)) hε.le)
  · exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (s i))
      (Finset.mem_range.mpr (lt_of_not_ge hkn))).trans hn

/-- Convergence of the empirical squared observable implies single-point
negligibility at the diffusive scale. -/
lemma scaled_value_of_sq_average (s : ℕ → ℝ) {L : ℝ}
    (hA : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, s i ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n ↦ |s n| / Real.sqrt n) atTop (𝓝 0) := by
  let A (n : ℕ) := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, s i ^ 2
  change Tendsto A atTop (𝓝 L) at hA
  have hshift : Tendsto (fun n ↦ A (n+1)) atTop (𝓝 L) := hA.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * s n ^ 2) atTop (𝓝 0) := by
    have hh := (hshift.sub hA).add (hinv.mul hshift)
    simp only [sub_self, zero_mul, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [A, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]
    field_simp
    ring
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    Real.sqrt_inv, Real.sqrt_sq_eq_abs, div_eq_inv_mul] using hroot

/-- For every L² observable, almost every fixed-start path has a uniformly
negligible endpoint correction between summation from time zero and time one. -/
theorem ae_fixedStart_lag {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsMarkovKernel K]
    (π : Measure S) [IsProbabilityMeasure π] (herg : Ergodic ErgodicTheory.shift (pathLaw K π))
    {f : S → ℝ} (hf : MemLp f 2 π) :
    ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x,
      Tendsto (fun n ↦ ‖polygonal f n (fun i ↦ ω (i+1)) - polygonal f n ω‖) atTop (𝓝 0) := by
  filter_upwards [ErgodicTheory.ae_fixedStart_pathAverage (historyKernel K) π herg hf.integrable_sq]
    with x hx
  filter_upwards [hx] with ω hω
  have hu := eventual_sqrt_max (fun i ↦ f (ω i)) (scaled_value_of_sq_average _ hω)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun _ ↦ ha.trans_le (norm_nonneg _)
  · intro ε hε
    filter_upwards [hu (ε/4) (by positivity), eventually_gt_atTop 0] with n hn hn0
    have hn' : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
    have hbound : ∀ k ≤ n, |partialSum f k (fun i ↦ ω (i+1)) - partialSum f k ω| ≤
        (ε/2) * Real.sqrt n := by
      intro k hk
      rw [partialSum_shift]
      calc
        _ ≤ |f (ω k)| + |f (ω 0)| := abs_sub _ _
        _ ≤ _ := by linarith [hn k hk, hn 0 (Nat.zero_le _)]
    apply lt_of_le_of_lt (polygonal_grid_bound f f _ _ n hbound)
    rw [← div_eq_inv_mul, mul_div_cancel_right₀ _ hn'.ne']
    linarith

/-- A uniform-in-probability partial-sum approximation yields convergence in
probability of the difference of the corresponding continuous interpolants. -/
theorem polygonal_difference_in_measure {S : Type*} [MeasurableSpace S]
    (P : Measure (ℕ → S)) [IsProbabilityMeasure P] (f : S → ℝ)
    (a : ℕ → (ℕ → S) → ℕ → ℝ)
    (hgrid : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ k ≤ n,
      ε * Real.sqrt n < |partialSum f k ω - partialSum id k (a n ω)|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ polygonal f n ω - polygonal id n (a n ω)) atTop 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hgrid (ε/2) (by positivity))
  · exact .of_forall fun n ↦ ENNReal.toReal_nonneg
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change ε ≤ ‖polygonal f n ω - polygonal id n (a n ω) - 0‖ at hω
  rw [sub_zero] at hω
  by_contra hno
  have hb (k : ℕ) (hk : k ≤ n) :
      |partialSum f k ω - partialSum id k (a n ω)| ≤ (ε/2) * Real.sqrt n :=
    le_of_not_gt fun hh ↦ hno ⟨k,hk,hh⟩
  have h := polygonal_grid_bound f id ω (a n ω) n hb
  have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [← div_eq_inv_mul, mul_div_cancel_right₀ _ hp.ne'] at h
  linarith

/-- Under the canonical fixed-start laws the endpoint correction preserves any
continuous-path weak limit and gives the literal right-continuous J1 theorem. -/
theorem fixedStart_polygonal_to_J1 {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K] (π : Measure S) [IsProbabilityMeasure π]
    (herg : Ergodic ErgodicTheory.shift (pathLaw K π)) {f : S → ℝ}
    (hm : Measurable f) (hf : MemLp f 2 π) (W : ProbabilityMeasure Path)
    (hpoly : ∀ᵐ x ∂π, TendstoInDistribution (polygonal f) atTop (id : Path → Path)
      (fun _ ↦ fixedStartLaw K x) (W : Measure Path)) :
    ∀ᵐ x ∂π, ∀ F : CadlagPath →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, F (stepPath f n ω) ∂fixedStartLaw K x)
        atTop (𝓝 (∫ z, F (continuousToCadlag z) ∂(W : Measure Path))) := by
  filter_upwards [ae_fixedStart_lag K π herg hf, hpoly] with x hlag hpoly
  have hnear : TendstoInMeasure (fixedStartLaw K x) (polygonalOne f - polygonal f) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((measurable_polygonalOne hm n).sub (measurable_polygonal hm n)).aestronglyMeasurable
    · filter_upwards [hlag] with ω hω
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hω
  have hpolyOne := path_limit_transfer (fixedStartLaw K x) (W : Measure Path)
    (polygonal f) (polygonalOne f) id hpoly hnear
    (fun n ↦ (measurable_polygonalOne hm n).aemeasurable)
  apply (j1_test_iff_path_convergence K f hm x W).mpr
  exact polygonalOne_to_step (fixedStartLaw K x) (W : Measure Path) f hm id measurable_id hpolyOne

/-- A functional weak limit for a polygonal approximation and a maximal grid
error tending to zero in fixed-start probability give all bounded continuous
tests for the stated J1 step paths. -/
theorem fixedStart_grid_approximation_to_J1 {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K] (π : Measure S) [IsProbabilityMeasure π]
    (herg : Ergodic ErgodicTheory.shift (pathLaw K π)) {f : S → ℝ}
    (hm : Measurable f) (hf : MemLp f 2 π) (W : ProbabilityMeasure Path)
    (a : ℕ → (ℕ → S) → ℕ → ℝ)
    (hwip : ∀ᵐ x ∂π, TendstoInDistribution (fun n ω ↦ polygonal id n (a n ω)) atTop
      (id : Path → Path) (fun _ ↦ fixedStartLaw K x) (W : Measure Path))
    (hgrid : ∀ᵐ x ∂π, ∀ ε > 0, Tendsto (fun n : ℕ ↦ (fixedStartLaw K x).real {ω | ∃ k ≤ n,
      ε * Real.sqrt n < |partialSum f k ω - partialSum id k (a n ω)|}) atTop (𝓝 0)) :
    ∀ᵐ x ∂π, ∀ F : CadlagPath →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, F (stepPath f n ω) ∂fixedStartLaw K x)
        atTop (𝓝 (∫ z, F (continuousToCadlag z) ∂(W : Measure Path))) := by
  apply fixedStart_polygonal_to_J1 K π herg hm hf W
  filter_upwards [hwip, hgrid] with x hx hgridx
  exact path_limit_transfer (fixedStartLaw K x) (W : Measure Path)
    (fun n ω ↦ polygonal id n (a n ω)) (polygonal f) id hx
    (polygonal_difference_in_measure (fixedStartLaw K x) f a hgridx)
    (fun n ↦ (measurable_polygonal hm n).aemeasurable)

/-- A proof of the unshifted polygonal theorem, with its original variance
hypothesis, gives the exact fixed-start conjecture as stated. -/
theorem polygonalFCLTTarget_implies_quenchedFCLTTarget :
    PolygonalFCLTTarget.{u} → QuenchedFCLTTarget.{u} := by
  intro h S _ K _ π _ f v hinv hrev herg hm hf hcenter hvar
  have hsame (n : ℕ) : variance (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw K π) =
      variance (partialSum f n) (pathLaw K π) := by
    apply herg.toMeasurePreserving.variance_fun_comp
    exact (show Measurable (partialSum f n) by
      unfold partialSum
      fun_prop (disch := assumption)).aemeasurable
  simp_rw [hsame] at hvar
  obtain ⟨W,hW,hconv⟩ := h S K π f v hinv hrev herg hm hf hcenter hvar
  refine ⟨W,hW,fixedStart_polygonal_to_J1 K π herg hm hf W ?_⟩
  exact hconv.mono fun x hx ↦ (test_iff_path_convergence K f hm x W).mp hx

end QuenchedKV.Perturbation
end PartPerturbation

section PartWienerIdentification
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators InnerProductSpace
open FixedStartKVTarget

namespace QuenchedKV.WienerIdentification

/-- The same observation time viewed as a nonnegative real. -/
def toNN : Time ↪ ℝ≥0 where
  toFun t := ⟨t.val,t.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg NNReal.toReal h)

def times (I : Finset Time) : Finset ℝ≥0 := I.map toNN

noncomputable def indexEquiv (I : Finset Time) : I ≃ times I :=
  Equiv.ofBijective (fun i : I ↦ (⟨toNN i, Finset.mem_map_of_mem _ i.property⟩ : times I)) (by
    constructor
    · intro i j h
      exact Subtype.ext (toNN.injective (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨t,ht⟩,rfl⟩)

noncomputable def observeScaled (v : ℝ≥0) (I : Finset Time) (z : times I → ℝ) (i : I) : ℝ :=
  Real.sqrt (v:ℝ) * z (indexEquiv I i)

theorem measurable_observeScaled (v : ℝ≥0) (I : Finset Time) : Measurable (observeScaled v I) :=
  Measurable.of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply _)

/-- The scaled Brownian finite-dimensional law with the original interval indices. -/
noncomputable def finiteLaw (v : ℝ≥0) (I : Finset Time) : ProbabilityMeasure (I → ℝ) :=
  ⟨(BrownianReal.projectiveFamily (times I)).map (observeScaled v I), inferInstance⟩

noncomputable def projectionVariance (v : ℝ≥0) (I : Finset Time) (u : I → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * u j * ((v : ℝ) * ((min i.val j.val : Time) : ℝ))

private theorem base_mean_variance {ι : Type*} [Fintype ι] (J : Finset ℝ≥0)
    (t : ι → J) (a : ι → ℝ) :
    (∫ z, ∑ i, a i * z (t i) ∂BrownianReal.projectiveFamily J) = 0 ∧
    variance (fun z : J → ℝ ↦ ∑ i, a i * z (t i)) (BrownianReal.projectiveFamily J) =
      ∑ i, ∑ j, a i * a j * ((min (t i).val (t j).val : ℝ≥0) : ℝ) := by
  let Q := BrownianReal.projectiveFamily J
  have hL (i : ι) : MemLp (fun z : J → ℝ ↦ a i * z (t i)) 2 Q :=
    (IsGaussian.hasGaussianLaw_id (μ := Q) |>.eval (t i)).memLp_two.const_mul _
  constructor
  · rw [integral_finsetSum _ (fun i _ ↦ (hL i).integrable (by norm_num))]
    simp only [Q, integral_const_mul, BrownianReal.integral_eval_projectiveFamily,
      mul_zero, Finset.sum_const_zero]
  · rw [variance_fun_sum hL]
    dsimp only [Q]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, BrownianReal.covariance_eval_projectiveFamily]
    simp only [mul_assoc]

private theorem base_hasLaw {ι : Type*} [Fintype ι] (J : Finset ℝ≥0)
    (t : ι → J) (a : ι → ℝ) :
    HasLaw (fun z : J → ℝ ↦ ∑ i, a i * z (t i))
      (gaussianReal 0 (∑ i, ∑ j, a i * a j * ((min (t i).val (t j).val : ℝ≥0) : ℝ)).toNNReal)
      (BrownianReal.projectiveFamily J) := by
  let F : (J → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (t i)
  have hF : (F : (J → ℝ) → ℝ) = fun z ↦ ∑ i, a i * z (t i) := by
    funext z
    simp [F,smul_eq_mul]
  have hg := IsGaussian.map_eq_gaussianReal (μ := BrownianReal.projectiveFamily J) F
  rw [hF] at hg
  obtain ⟨hmean,hvar⟩ := base_mean_variance J t a
  exact ⟨(F.continuous.measurable.aemeasurable.congr (.of_forall fun z ↦ congrFun hF z)),
    by simpa only [hmean,hvar] using hg⟩

private theorem scaled_variance (v : ℝ≥0) (I : Finset Time) (u : I → ℝ) :
    (∑ i, ∑ j, (u i * Real.sqrt v) * (u j * Real.sqrt v) *
      ((min ((indexEquiv I i).val) ((indexEquiv I j).val) : ℝ≥0) : ℝ)) = projectionVariance v I u := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (u i * Real.sqrt v) * (u j * Real.sqrt v) * min (i.val : ℝ) (j.val : ℝ) = _
  have h := Real.sq_sqrt v.coe_nonneg
  change _ = u i * u j * ((v : ℝ) * min (i.val : ℝ) (j.val : ℝ))
  calc
    _ = u i * u j * ((Real.sqrt v)^2 * min (i.val : ℝ) (j.val : ℝ)) := by ring
    _ = _ := by rw [h]

theorem projectionVariance_nonneg (v : ℝ≥0) (I : Finset Time) (u : I → ℝ) :
    0 ≤ projectionVariance v I u := by
  rw [← scaled_variance, ← (base_mean_variance (times I) (indexEquiv I) (fun i ↦ u i * Real.sqrt v)).2]
  exact variance_nonneg _ _

/-- All scalar projections, including degenerate projections, have the required Gaussian law. -/
theorem projection_hasLaw (v : ℝ≥0) (I : Finset Time) (u : EuclideanSpace ℝ I) :
    HasLaw (fun z : I → ℝ ↦ ⟪WithLp.toLp 2 z,u⟫_ℝ)
      (gaussianReal 0 (projectionVariance v I u).toNNReal) (finiteLaw v I : Measure (I → ℝ)) := by
  let F : (I → ℝ) → ℝ := fun z ↦ ⟪WithLp.toLp 2 z,u⟫_ℝ
  have mF : Measurable F := ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).inner continuous_const).measurable
  have hF : F ∘ observeScaled v I = fun z ↦ ∑ i, (u i * Real.sqrt v) * z (indexEquiv I i) := by
    funext z
    simp only [F,Function.comp_apply,PiLp.inner_apply,Real.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (Real.sqrt v * z _) * u i = _
    ring
  have h := (base_hasLaw (times I) (indexEquiv I) (fun i ↦ u i * Real.sqrt v)).map_eq
  refine ⟨mF.aemeasurable,?_⟩
  change ((BrownianReal.projectiveFamily (times I)).map (observeScaled v I)).map F = _
  rw [Measure.map_map mF (measurable_observeScaled v I), hF, h, scaled_variance]

private theorem exists_timeIndex (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ 1) :
    ∃ J : Finset Time, times J = I := by
  let J := I.preimage toNN toNN.injective.injOn
  refine ⟨J,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp ht
  · intro hx
    let t : Time := ⟨x,x.coe_nonneg,by exact_mod_cast hI x hx⟩
    exact Finset.mem_map.mpr ⟨t,Finset.mem_preimage.mpr hx,rfl⟩

/-- The finite-dimensional laws on interval-indexed coordinates give exactly the
scaled Wiener law in the target theorem, whose finite time sets use nonnegative reals. -/
theorem isScaledWiener_of_finiteLaw (v : ℝ≥0) (W : ProbabilityMeasure Path)
    (h : ∀ I : Finset Time, W.map (QuenchedKV.PathIdentification.sample I) = finiteLaw v I) :
    IsScaledWienerLaw v W := by
  intro I hI
  obtain ⟨J,rfl⟩ := exists_timeIndex I hI
  let e := indexEquiv J
  let G : (J → ℝ) → (times J → ℝ) := fun z t ↦ z (e.symm t)
  have mG : Measurable G := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let A : Path → times J → ℝ := fun z t ↦ z ⟨(t.val : ℝ), t.val.coe_nonneg,
    by exact_mod_cast hI t.val t.property⟩
  have hA : A = G ∘ QuenchedKV.PathIdentification.sample J := by
    funext z t
    apply congrArg (fun a : Time ↦ z a)
    apply Subtype.ext
    exact (congrArg (fun j : times J ↦ (j.val : ℝ)) (e.apply_symm_apply t)).symm
  have mb : Measurable (QuenchedKV.PathIdentification.sample J) :=
    (QuenchedKV.PathIdentification.continuous_sample J).measurable
  have hG : G ∘ observeScaled v J = fun z t ↦ Real.sqrt (v:ℝ) * z t := by
    funext z t
    exact congrArg (fun i ↦ Real.sqrt (v:ℝ) * z i) (e.apply_symm_apply t)
  change HasLaw A _ _
  refine ⟨(hA ▸ (mG.comp mb)).aemeasurable,?_⟩
  have hmap := congrArg ProbabilityMeasure.toMeasure (h J)
  change (W : Measure Path).map (QuenchedKV.PathIdentification.sample J) =
    (BrownianReal.projectiveFamily (times J)).map (observeScaled v J) at hmap
  rw [hA, ← Measure.map_map mG mb, hmap, Measure.map_map mG (measurable_observeScaled v J), hG]

theorem limit_projection_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (v : ℝ≥0) (I : Finset Time) (u : EuclideanSpace ℝ I)
    (h : TendstoInDistribution Y atTop id (fun _ ↦ P)
      (gaussianReal 0 (projectionVariance v I u).toNNReal)) :
    TendstoInDistribution Y atTop (fun z : I → ℝ ↦ ⟪WithLp.toLp 2 z,u⟫_ℝ)
      (fun _ ↦ P) (finiteLaw v I : Measure (I → ℝ)) := by
  have hl := projection_hasLaw v I u
  refine ⟨h.forall_aemeasurable, hl.aemeasurable, ?_⟩
  simpa only [hl.map_eq, Measure.map_id] using h.tendsto

theorem exists_limit_of_tight_gaussian_projections {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → Path) (hX : ∀ n, Measurable (X n)) (v : ℝ≥0)
    (htight : IsTightMeasureSet {((m : ProbabilityMeasure Path) : Measure Path) |
      m ∈ Set.range (fun n ↦ P.map (X n))})
    (hproj : ∀ (I : Finset Time) (u : EuclideanSpace ℝ I),
      TendstoInDistribution (fun n ω ↦ ⟪WithLp.toLp 2 (QuenchedKV.PathIdentification.sample I (X n ω)),u⟫_ℝ)
      atTop id (fun _ ↦ (P : Measure Ω)) (gaussianReal 0 (projectionVariance v I u).toNNReal)) :
    ∃ W : ProbabilityMeasure Path, (∀ I, W.map (QuenchedKV.PathIdentification.sample I) = finiteLaw v I) ∧
      Tendsto (fun n ↦ P.map (X n)) atTop (𝓝 W) := by
  apply QuenchedKV.PathIdentification.exists_path_limit_of_tight_scalar_projections P X hX (finiteLaw v) htight
  intro I u
  exact limit_projection_of_gaussian _ _ v I u (hproj I u)

/-- Tight Gaussian path limits for almost all initial states share one deterministic Wiener law. -/
theorem common_scaled_limit {S : Type*} [MeasurableSpace S] (π : Measure S) [IsProbabilityMeasure π]
    (v : ℝ≥0) (p : S → ℕ → ProbabilityMeasure Path)
    (h : ∀ᵐ x ∂π, ∃ W : ProbabilityMeasure Path,
      (∀ I, W.map (QuenchedKV.PathIdentification.sample I) = finiteLaw v I) ∧ Tendsto (p x) atTop (𝓝 W)) :
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧ ∀ᵐ x ∂π, Tendsto (p x) atTop (𝓝 W) := by
  obtain ⟨x, W, hW, _⟩ := h.exists
  refine ⟨W, isScaledWiener_of_finiteLaw v W hW,?_⟩
  filter_upwards [h] with y hy
  obtain ⟨U,hU,hy⟩ := hy
  exact (QuenchedKV.PathIdentification.path_law_ext U W (fun I ↦ (hU I).trans (hW I).symm)) ▸ hy

end QuenchedKV.WienerIdentification
end PartWienerIdentification

section PartMartingaleProjections
open MeasureTheory ProbabilityTheory Filter Set FixedStartKVTarget
open scoped ProbabilityTheory ENNReal NNReal Topology BigOperators InnerProductSpace

namespace QuenchedKV.MartingaleProjections

universe v

open ScalarBridge ErgodicTheory
open PathIdentification (observation observation_le observationWeight observationWeight_bound
  observationWeight_rowSum observationWeight_clock_limit)

variable {E : Type*} [MeasurableSpace E]
variable (K : Kernel E E) [IsMarkovKernel K]
variable (π : Measure E) [IsProbabilityMeasure π]

noncomputable def polygonalMart (d : E × E → ℝ) (n : ℕ) (ω : ℕ → E) : Path :=
  polygonal id n (fun i ↦ edgeValue d i ω)

noncomputable def stepAt (d : E × E → ℝ) (n : ℕ) (ω : ℕ → E) (t : Time) : ℝ :=
  (∑ i ∈ Finset.range (observation n t), edgeValue d i ω) / Real.sqrt n

theorem measurable_polygonalMart {d : E × E → ℝ} (hd : Measurable d) (n : ℕ) :
    Measurable (polygonalMart d n) :=
  (measurable_polygonal measurable_id n).comp <| measurable_pi_iff.mpr fun i ↦
    hd.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)))

theorem measurable_stepAt {d : E × E → ℝ} (hd : Measurable d) (n : ℕ) (t : Time) :
    Measurable (fun ω ↦ stepAt d n ω t) := by
  unfold stepAt edgeValue
  fun_prop

/-- The actual weighted step-path projections converge to normals with the
Brownian covariance, on one full stationary set for every finite index type. -/
theorem ae_step_projection_clt
    (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, ∀ (ι : Type v) [Fintype ι] (u : ι → ℝ) (t : ι → Time), TendstoInDistribution
      (fun n ω ↦ ∑ j, u j * stepAt d n ω (t j)) atTop id
      (fun _ ↦ fixedStartLaw K x)
      (gaussianReal 0 (∑ j, ∑ k, u j * u k *
        ((∫ z, d z^2 ∂(π ⊗ₘ K)) * (min (t j) (t k) : Time))).toNNReal) := by
  classical
  filter_upwards [ae_weighted_edge_clt K π hinv herg d hd hd2 hc,
    ae_fixedStart_edgeBracket (historyKernel K) π herg K hd2] with x hw hbr
  intro ι _ u t
  let V := ∑ j, ∑ k, u j * u k * ((∫ z, d z^2 ∂(π ⊗ₘ K)) * (min (t j) (t k) : Time))
  have hclock : ∀ᵐ ω ∂fixedStartLaw K x, Tendsto (fun n ↦
      ∑ i ∈ Finset.range n, (observationWeight u t n i)^2 * edgeBracket K d (ω i))
      atTop (𝓝 V) := by
    filter_upwards [hbr] with ω hω
    apply observationWeight_clock_limit
    simpa only [pathAverage, div_eq_inv_mul] using hω
  have vpos : 0 ≤ V := by
    obtain ⟨ω, hω⟩ := hclock.exists
    exact ge_of_tendsto hω (.of_forall fun n ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg (fun y ↦ sq_nonneg (d (ω i,y)))))
  have Cpos : 0 < 1 + ∑ j, |u j| := by positivity
  have h := hw (observationWeight u t) (1 + ∑ j, |u j|) Cpos
    (fun n _ i _ ↦ (observationWeight_bound u t n i).trans <|
      div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _))
    V vpos hclock
  simpa only [observationWeight_rowSum, stepAt, V] using h

/-- Square-integrable stationary edge increments have asymptotically negligible
maximum jump under almost every fixed-start path law. -/
theorem ae_small_jumps (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K)) :
    ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ i ≤ n, |edgeValue d i ω| ≤ ε * Real.sqrt n := by
  have hp : MeasurePreserving (fun ω : ℕ → E ↦ (ω 0,ω 1)) (pathLaw K π) (π ⊗ₘ K) :=
    ⟨(measurable_pi_apply 0).prodMk (measurable_pi_apply 1), PathKernel.edge_stationary K π hinv 0⟩
  have hi : Integrable (fun ω ↦ edgeValue d 0 ω ^ 2) (pathLaw K π) :=
    hp.integrable_comp_of_integrable hd2
  have havg := trajectory_disintegration (historyKernel K) π (ae_birkhoff herg hi)
  filter_upwards [havg] with x hx
  filter_upwards [hx] with ω hω
  apply Perturbation.eventual_sqrt_max
  apply Perturbation.scaled_value_of_sq_average
  simpa only [birkhoffAverage, birkhoffSum, Rat.cast_natCast, Rat.cast_inv, smul_eq_mul,
    edgeValue, shift_iterate, zero_add, Nat.add_comm 1] using hω

/-- In particular the probabilities of jumps exceeding any positive threshold
at the diffusive scale tend to zero. -/
theorem ae_small_jump_prob (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K)) :
    ∀ᵐ x ∂π, ∀ ε > 0, Tendsto (fun n : ℕ ↦ fixedStartLaw K x
      {ω | ∃ i < n, ε < |edgeValue d i ω| / Real.sqrt n}) atTop (𝓝 0) := by
  filter_upwards [ae_small_jumps K π hinv herg d hd2] with x hx
  intro ε hε
  let A (n : ℕ) : Set (ℕ → E) := {ω | ∃ i < n, ε < |edgeValue d i ω| / Real.sqrt n}
  have hm (n : ℕ) : MeasurableSet (A n) := by
    change MeasurableSet {ω : ℕ → E | ∃ i < n, ε < |edgeValue d i ω| / Real.sqrt n}
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i < n
    · simp only [hi, true_and]
      apply measurableSet_lt measurable_const
      unfold edgeValue
      fun_prop
    simp [hi]
  have hv := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (As := A) (μ := fixedStartLaw K x) atTop MeasurableSet.empty hm (by
      filter_upwards [hx] with ω hω
      filter_upwards [hω ε hε, eventually_gt_atTop (0:ℕ)] with n hn hn0
      change (∃ i < n, ε < |edgeValue d i ω| / Real.sqrt n) ↔ False
      refine iff_false_intro ?_
      rintro ⟨i, hi, hb⟩
      exact (not_lt_of_ge ((div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn0))).mpr
        (hn i hi.le))) hb)
  simpa only [measure_empty] using hv

omit [MeasurableSpace E] in
/-- A linear interpolation and its left-endpoint sample differ by at most the
single jump in the interval containing the observation time. -/
theorem polygonal_step_gap (d : E × E → ℝ) (n : ℕ) (ω : ℕ → E) (t : Time) :
    |polygonalMart d n ω t - stepAt d n ω t| ≤
      |edgeValue d (observation n t) ω| / Real.sqrt n := by
  classical
  let k := observation n t
  let s (i : ℕ) := edgeValue d i ω
  let w (i : ℕ) := max 0 (min 1 ((n : ℝ) * (t : ℝ) - i))
  have hk : k ≤ n := observation_le n t
  have hfilter : (Finset.range n).filter (fun i ↦ i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hpre : (∑ i ∈ Finset.range k, s i) =
      ∑ i ∈ Finset.range n, (if i < k then s i else 0) := by
    rw [← Finset.sum_filter, hfilter]
  have hfloor : (k : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.property.1)
  have hceil : (n : ℝ) * t < k+1 := Nat.lt_floor_add_one _
  have hr (i : ℕ) : |s i * w i - (if i < k then s i else 0)| ≤
      if i = k then |s k| else 0 := by
    rcases lt_trichotomy i k with h | rfl | h
    · have h1 : (1:ℝ) ≤ (n : ℝ) * t - i := by
        have hij : (i:ℝ)+1 ≤ k := by exact_mod_cast h
        linarith
      simp [w, min_eq_left h1, h, h.ne]
    · simp only [lt_irrefl, ↓reduceIte, sub_zero, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ w k)]
        exact max_le (by norm_num) (min_le_left _ _))
    · have h1 : (n : ℝ)*t - i ≤ 0 := by
        have hij : (k:ℝ)+1 ≤ i := by exact_mod_cast h
        linarith
      have hmin : min 1 ((n:ℝ)*t-i) ≤ 0 := (min_le_right _ _).trans h1
      simp [w, max_eq_left hmin, h.not_gt, h.ne']
  have hraw :
      |(∑ i ∈ Finset.range n, s i*w i) - ∑ i ∈ Finset.range k, s i| ≤ |s k| := by
    rw [hpre, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range n, |s i*w i - (if i < k then s i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, (if i = k then |s k| else 0) :=
        Finset.sum_le_sum (fun i _ ↦ hr i)
      _ ≤ |s k| := by
        simp only [Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> simp [abs_nonneg]
  change |(Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, s i*w i) -
    ((∑ i ∈ Finset.range k, s i)/Real.sqrt n)| ≤ |s k| / Real.sqrt n
  rw [div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (Real.sqrt_nonneg _))

omit [MeasurableSpace E] in
theorem interpolation_gap_limit (d : E × E → ℝ) (ω : ℕ → E)
    (hj : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, |edgeValue d i ω| ≤ ε * Real.sqrt n)
    (t : Time) : Tendsto (fun n ↦ polygonalMart d n ω t - stepAt d n ω t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ .of_forall (fun n ↦ ha.trans_le (abs_nonneg _)), ?_⟩
  intro ε hε
  filter_upwards [hj (ε/2) (by positivity), eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  exact (polygonal_step_gap d n ω t).trans_lt <|
    ((div_le_iff₀ hs).mpr (hn _ (observation_le n t))).trans_lt (half_lt_self hε)

/-- Scalar projections of the actual linearly interpolated martingale have
their scaled Brownian finite-dimensional limits simultaneously for each
finite collection of observation times and all real coefficients. -/
theorem ae_polygonal_projection_clt (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, ∀ (ι : Type v) [Fintype ι] (u : ι → ℝ) (t : ι → Time), TendstoInDistribution
      (fun n ω ↦ ∑ j, u j * polygonalMart d n ω (t j)) atTop id
      (fun _ ↦ fixedStartLaw K x)
      (gaussianReal 0 (∑ j, ∑ k, u j * u k *
        ((∫ z, d z^2 ∂(π ⊗ₘ K)) * (min (t j) (t k) : Time))).toNNReal) := by
  filter_upwards [ae_step_projection_clt K π hinv herg d hd hd2 hc,
    ae_small_jumps K π hinv herg d hd2] with x hw hj
  intro ι _ u t
  let Y (n : ℕ) (ω : ℕ → E) := ∑ j, u j * polygonalMart d n ω (t j)
  have hm (n : ℕ) : Measurable (Y n) :=
    Finset.measurable_fun_sum _ (fun j _ ↦ ((ContinuousMap.measurable_eval (t j)).comp
      (measurable_polygonalMart hd n)).const_mul (u j))
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y id (hw ι u t) _ (fun n ↦ (hm n).aemeasurable)
  apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n).aestronglyMeasurable.sub
    ((hw ι u t).forall_aemeasurable n).aestronglyMeasurable)
  filter_upwards [hj] with ω hω
  have h := tendsto_finsetSum Finset.univ (fun j _ ↦ (interpolation_gap_limit d ω hω (t j)).const_mul (u j))
  simpa only [Y, Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, mul_zero,
    Finset.sum_const_zero] using h

/-- All deterministic time intervals simultaneously have normed discrete
martingale increments converging to the Brownian increment law. -/
theorem ae_segment_clt (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, ∀ s t : Time, s ≤ t → TendstoInDistribution
      (fun n ω ↦ stepAt d n ω t - stepAt d n ω s) atTop id
      (fun _ ↦ fixedStartLaw K x)
      (gaussianReal 0 ((∫ z, d z^2 ∂(π ⊗ₘ K)) * ((t:ℝ) - (s:ℝ))).toNNReal) := by
  filter_upwards [ae_step_projection_clt K π hinv herg d hd hd2 hc] with x hx
  intro s t hst
  have h := hx (Fin 2) ![-1,1] ![s,t]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self, min_eq_left hst, min_eq_right hst, neg_mul, one_mul, mul_one,
    neg_neg] at h
  convert h using 2
  · funext ω
    ring
  · congr 2
    ring

/-- The polygonal martingale Cramér–Wold projection has exactly the
one-dimensional marginal of the scaled Wiener projective family. -/
theorem ae_wiener_projections (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) (v : ℝ≥0)
    (hv : (∫ z, d z ^ 2 ∂(π ⊗ₘ K)) = (v : ℝ)) :
    ∀ᵐ x ∂π, ∀ (I : Finset Time) (u : EuclideanSpace ℝ I), TendstoInDistribution
      (fun n ω ↦ ⟪WithLp.toLp 2 (PathIdentification.sample I (polygonalMart d n ω)),u⟫_ℝ)
      atTop id (fun _ ↦ fixedStartLaw K x)
      (gaussianReal 0 (WienerIdentification.projectionVariance v I u).toNNReal) := by
  filter_upwards [ae_polygonal_projection_clt K π hinv herg d hd hd2 hc] with x hx
  intro I u
  have h := hx (↥I) (fun j ↦ u j) (fun j ↦ j.val)
  simpa only [PiLp.inner_apply, Real.inner_apply, PiLp.toLp_apply, PathIdentification.sample,
    WienerIdentification.projectionVariance, hv, mul_comm] using h

end QuenchedKV.MartingaleProjections
end PartMartingaleProjections

section PartMaximal
namespace QuenchedKV.Maximal
open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

/-- A single band of the truncation of the absolute value. -/
def clip (r x : ℝ) : ℝ := min r (max 0 (|x| - r))

private lemma clip_eq (r : ℝ) (hr : 0 ≤ r) (x : ℝ) :
    clip r x = min (2*r) |x| - min r |x| := by
  unfold clip
  rcases le_or_gt |x| r with h | h
  · rw [max_eq_left (by linarith), min_eq_right hr, min_eq_right h,
      min_eq_right (by linarith : |x| ≤ 2*r), sub_self]
  · rw [max_eq_right (by linarith), min_eq_left h.le]
    rcases le_or_gt |x| (2*r) with h' | h'
    · rw [min_eq_right h', min_eq_right (by linarith : |x|-r ≤ r)]
    · rw [min_eq_left h'.le, min_eq_left (by linarith : r ≤ |x|-r)]
      ring

private lemma sum_sq_le_sq_sum (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    ∑ j ∈ Finset.range n, (d j)^2 ≤ (∑ j ∈ Finset.range n, d j)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have h₁ := Finset.sum_nonneg (s := Finset.range n) (fun j _ ↦ hd j)
    nlinarith [mul_nonneg h₁ (hd n)]

private lemma sum_clip_sq_of_le {δ x y : ℝ} (hδ : 0 ≤ δ) (hxy : |x| ≤ |y|) (n : ℕ) :
    ∑ j ∈ Finset.range n, (clip (δ*2^j) y - clip (δ*2^j) x)^2 ≤ (y-x)^2 := by
  let d := fun j : ℕ ↦ clip (δ*2^j) y - clip (δ*2^j) x
  let cap := fun j : ℕ ↦ min (δ*2^j) |y| - min (δ*2^j) |x|
  have hstep (j : ℕ) : d j = cap (j+1) - cap j := by
    have hr : 0 ≤ δ * (2 : ℝ)^j := by positivity
    dsimp [d,cap]
    rw [clip_eq _ hr, clip_eq _ hr, pow_succ]
    ring_nf
  have hsum : (∑ j ∈ Finset.range n, d j) = cap n - cap 0 := by
    simp_rw [hstep]
    exact Finset.sum_range_sub cap n
  have hd (j : ℕ) : 0 ≤ d j := by
    exact sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right hxy _)))
  have hcap₀ : 0 ≤ cap 0 := sub_nonneg.mpr (min_le_min_left _ hxy)
  have hcap : cap n ≤ |y| - |x| := by
    dsimp [cap]
    rcases le_or_gt (δ*2^n) |x| with hx | hx
    · rw [min_eq_left hx, min_eq_left (hx.trans hxy)]
      linarith
    · rw [min_eq_right hx.le]
      exact sub_le_sub_right (min_le_right _ _) _
  have hmod : |y| - |x| ≤ |y-x| := by
    simpa using abs_sub_abs_le_abs_sub y x
  have hD : (∑ j ∈ Finset.range n, d j) ≤ |y-x| := by rw [hsum]; linarith
  calc
    _ ≤ (∑ j ∈ Finset.range n, d j)^2 := sum_sq_le_sq_sum d hd n
    _ ≤ |y-x|^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hd j) hD 2
    _ = _ := sq_abs _

theorem sum_clip_sq_le (δ x y : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (clip (δ*2^j) y - clip (δ*2^j) x)^2 ≤ (y-x)^2 := by
  rcases le_total |x| |y| with h | h
  · exact sum_clip_sq_of_le hδ h n
  · have hswap (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
    rw [hswap y x]
    simp_rw [hswap (clip _ y) (clip _ x)]
    exact sum_clip_sq_of_le hδ h n

/-- Twice the usual Dirichlet energy when Γ is the stationary edge law. -/
noncomputable def edgeEnergy {S : Type*} [MeasurableSpace S]
    (Γ : Measure (S × S)) (v : S → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ((v p.2 - v p.1)^2) ∂Γ

theorem tsum_clip_energy_le {S : Type*} [MeasurableSpace S]
    (Γ : Measure (S × S)) (v : S → ℝ) (hv : Measurable v) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∑' j : ℕ, edgeEnergy Γ (fun x ↦ clip (δ*2^j) (v x)) ≤ edgeEnergy Γ v := by
  unfold edgeEnergy
  rw [← lintegral_tsum]
  · apply lintegral_mono
    intro p
    dsimp only
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sum_clip_sq_le _ _ _ hδ n)
  · intro i
    unfold clip
    fun_prop

private lemma clip_low {r x : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ r) : clip r x = 0 := by
  simp [clip, max_eq_left (sub_nonpos.mpr hx), min_eq_right hr]

private lemma clip_high {r x : ℝ} (hr : 0 ≤ r) (hx : 2*r ≤ |x|) : clip r x = r := by
  rw [clip, max_eq_right (by linarith), min_eq_left (by linarith)]

variable {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]

/-- A weak quadratic maximal inequality, expressed on the actual path law
and stationary edge law. The same constant must work for every bounded
measurable state observable, threshold, and horizon. -/
def WeakMaximalInequality (P : Measure Ω) (Γ : Measure (S × S))
    (Y : ℕ → Ω → S) (C : ℝ≥0) : Prop :=
  ∀ (H : S → ℝ), Measurable H → (∃ B : ℝ, ∀ x, |H x| ≤ B) →
    ∀ (m : ℕ) (z : ℝ), 0 < z →
      P {ω | ∃ k ≤ m, z ≤ |H (Y k ω) - H (Y 0 ω)|} ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) / z^2) * edgeEnergy Γ H

/-- The largest absolute observation from time zero through time n inclusive. -/
noncomputable def pathMaximum (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n+1)).sup' (by simp) (fun k ↦ |s k|)

private lemma pathMaximum_nonneg (s : ℕ → ℝ) (n : ℕ) : 0 ≤ pathMaximum s n := by
  exact (abs_nonneg (s 0)).trans (Finset.le_sup' (fun k ↦ |s k|) (by simp))

private lemma pathMaximum_le {s : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (h : ∀ k ≤ n, |s k| ≤ B) : pathMaximum s n ≤ B :=
  Finset.sup'_le _ _ (fun k hk ↦ h k (by simpa using hk))


private lemma sq_pow_two (j : ℕ) : ((2 : ℝ)^j)^2 = (4:ℝ)^j := by
  rw [←pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private lemma radius_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j : ℕ ↦ δ * 2^j) atTop atTop :=
  Filter.Tendsto.const_mul_atTop hδ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private def overshootEvent (Y : ℕ → Ω → S) (v : S → ℝ) (δ : ℝ) (j : ℕ) : Set Ω :=
  {ω | |v (Y 0 ω)| ≤ δ * 2^j ∧ ∃ k ≤ 4^j, 2*(δ*2^j) ≤ |v (Y k ω)|}

private lemma measure_overshootEvent_le
    (P : Measure Ω) (Γ : Measure (S × S)) (Y : ℕ → Ω → S) (C : ℝ≥0)
    (hm : WeakMaximalInequality P Γ Y C) (v : S → ℝ) (hv : Measurable v)
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    P (overshootEvent Y v δ j) ≤
      ((C : ℝ≥0∞) * ENNReal.ofReal (1/δ^2)) *
        edgeEnergy Γ (fun x ↦ clip (δ*2^j) (v x)) := by
  let r : ℝ := δ*2^j
  let H : S → ℝ := fun x ↦ clip r (v x)
  have hr : 0 < r := by dsimp [r]; positivity
  have hmH : Measurable H := by unfold H clip; fun_prop
  have hbH : ∃ B : ℝ, ∀ x, |H x| ≤ B := by
    refine ⟨r, fun x ↦ ?_⟩
    have h0 : 0 ≤ H x := le_min hr.le (le_max_left ..)
    rw [abs_of_nonneg h0]
    exact min_le_left .. 
  have hsub : overshootEvent Y v δ j ⊆
      {ω | ∃ k ≤ 4^j, r ≤ |H (Y k ω) - H (Y 0 ω)|} := by
    rintro ω ⟨h₀,k,hk,hval⟩
    refine ⟨k,hk,?_⟩
    change r ≤ |clip r (v (Y k ω)) - clip r (v (Y 0 ω))|
    rw [clip_high hr.le hval, clip_low hr.le h₀, sub_zero, abs_of_pos hr]
  have hscale : ((4^j : ℕ) : ℝ) / r^2 = 1/δ^2 := by
    push_cast
    dsimp [r]
    rw [mul_pow, sq_pow_two]
    field_simp
  have hbound := (measure_mono hsub).trans (hm H hmH hbH (4^j) r hr)
  simpa only [hscale] using hbound

private lemma ae_dyadic_bound_of_maximal
    (P : Measure Ω) (Γ : Measure (S × S)) (Y : ℕ → Ω → S) (C : ℝ≥0)
    (hm : WeakMaximalInequality P Γ Y C) (v : S → ℝ) (hv : Measurable v)
    (henergy : edgeEnergy Γ v ≠ ∞) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ∀ k ≤ 4^j, |v (Y k ω)| < 2*(δ*2^j) := by
  let c : ℝ≥0∞ := (C : ℝ≥0∞) * ENNReal.ofReal (1/δ^2)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hsum : ∑' j : ℕ, P (overshootEvent Y v δ j) ≤ c * edgeEnergy Γ v := by
    calc
      _ ≤ ∑' j : ℕ, c * edgeEnergy Γ (fun x ↦ clip (δ*2^j) (v x)) :=
          tsum_le_tsum (fun j ↦ measure_overshootEvent_le P Γ Y C hm v hv δ hδ j)
      _ = c * ∑' j : ℕ, edgeEnergy Γ (fun x ↦ clip (δ*2^j) (v x)) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (tsum_clip_energy_le Γ v hv δ hδ.le) c
  have hbc := ae_eventually_notMem
    (hs := (hsum.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc henergy))).ne)
  filter_upwards [hbc] with ω hω
  have hb : ∀ᶠ j : ℕ in atTop, |v (Y 0 ω)| ≤ δ*2^j :=
    (radius_tendsto δ hδ).eventually_ge_atTop _
  filter_upwards [hω, hb] with j hj hb'
  intro k hk
  exact lt_of_not_ge (fun hge ↦ hj ⟨hb', k, hk, hge⟩)

private lemma interpolate {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ j : ℕ in atTop, ∀ k ≤ 4^j, |s k| < 2*(δ*2^j)) :
    ∀ᶠ n : ℕ in atTop, pathMaximum s n / Real.sqrt n ≤ 4*δ := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (4^J), eventually_ge_atTop 1] with n hn hpos
  let j := Nat.log 4 n
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hlo : 4^j ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hmax : pathMaximum s n ≤ 2*(δ*2^(j+1)) :=
    pathMaximum_le (fun k hk ↦ (hJ (j+1) (by omega) k (hk.trans hhi.le)).le)
  have hroot : (2:ℝ)^j ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by
    rw [sq_pow_two]; exact_mod_cast hlo)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  apply (div_le_iff₀ (Real.sqrt_pos.2 hn0)).2
  calc
    pathMaximum s n ≤ 2*(δ*2^(j+1)) := hmax
    _ = 4*δ*2^j := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

/-- Finite edge energy and a reversible weak maximal bound imply almost sure
subdiffusivity of the entire maximum, although the state function need not lie
in L². Energy is defined by the stationary edge integral. -/
theorem finite_energy_overshoot_of_maximal
    (P : Measure Ω) (Γ : Measure (S × S)) (Y : ℕ → Ω → S) (C : ℝ≥0)
    (hm : WeakMaximalInequality P Γ Y C) (v : S → ℝ) (hv : Measurable v)
    (henergy : edgeEnergy Γ v ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ pathMaximum (fun k ↦ v (Y k ω)) n / Real.sqrt n)
      atTop (𝓝 0) := by
  have h_all : ∀ l : ℕ, ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ∀ k ≤ 4^j,
      |v (Y k ω)| < 2*((1/((l:ℝ)+1))*2^j) :=
    fun l ↦ ae_dyadic_bound_of_maximal P Γ Y C hm v hv henergy _ (by positivity)
  filter_upwards [ae_all_iff.mpr h_all] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l,hl⟩ := exists_nat_gt (4/ε)
  have hsmall : 4*(1/((l:ℝ)+1)) < ε := by
    have hmul := (div_lt_iff₀ hε).mp hl
    have hp : 0 < (l:ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_iff₀ hp]
    nlinarith
  have ht := interpolate (s := fun k ↦ v (Y k ω)) (δ := 1/((l:ℝ)+1))
    (by positivity) (hω l)
  filter_upwards [ht] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (pathMaximum_nonneg _ _) (Real.sqrt_nonneg _))]
  exact hn.trans_lt hsmall



open ProbabilityTheory

/-- The square of a real square-integrable martingale is a submartingale. -/
theorem martingale_squared_submartingale (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F P) (hL2 : ∀ i, MemLp (M i) 2 P) :
    Submartingale (fun i ω ↦ M i ω ^ 2) F P := by
  refine ⟨fun i ↦ (hM.stronglyMeasurable i).pow 2, ?_, fun i ↦ (hL2 i).integrable_sq⟩
  intro i j hij
  have hn : 0 ≤ᵐ[P] condVar (F i) (M j) P := by
    apply condExp_nonneg
    exact ae_of_all _ fun ω ↦ sq_nonneg _
  filter_upwards [hn, condVar_ae_eq_condExp_sq_sub_sq_condExp (F.le i) (hL2 j),
    hM.condExp_ae_eq hij] with ω hw heq hv
  change M i ω ^ 2 ≤ (P[(M j)^2 | F i]) ω
  dsimp only [Pi.sub_apply,Pi.pow_apply] at heq
  rw [hv] at heq
  change 0 ≤ _ at hw
  linarith

/-- Doob's weak L² maximal bound in the same units as the threshold. -/
theorem martingale_maximal_prob (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F P) (hL2 : ∀ i, MemLp (M i) 2 P)
    (n : ℕ) (z : ℝ) (hz : 0<z) :
    P {ω | ∃ k ≤ n, z ≤ |M k ω|} ≤ ENNReal.ofReal ((∫ ω, M n ω ^ 2 ∂P)/z^2) := by
  let b : ℝ≥0 := ⟨z^2, sq_nonneg _⟩
  have hw := maximal_ineq (martingale_squared_submartingale P F M hM hL2)
    (fun i ω ↦ sq_nonneg _) (ε := b) n
  have hsub : {ω | ∃ k ≤ n, z ≤ |M k ω|} ⊆
      {ω | (b:ℝ) ≤ (Finset.range (n+1)).sup' (by simp) (fun k ↦ M k ω ^ 2)} := by
    rintro ω ⟨k,hk,hv⟩
    change (b:ℝ) ≤ _
    apply (Finset.le_sup'_iff _).mpr
    refine ⟨k, by simpa using hk, ?_⟩
    exact (pow_le_pow_left₀ hz.le hv 2).trans_eq (sq_abs _)
  have ht := hw.trans (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral ((hL2 n).integrable_sq)
      (ae_of_all P fun ω ↦ sq_nonneg (M n ω))))
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hz)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hz)))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg z)]
  exact (mul_le_mul_right (measure_mono hsub) (b:ℝ≥0∞)).trans ht

/-- Orthogonal-increment identity under the given path measure. -/
theorem martingale_increment_isometry (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F P) (hL2 : ∀ i, MemLp (M i) 2 P)
    (i j : ℕ) (hij : i ≤ j) :
    (∫ ω, (M j ω - M i ω)^2 ∂P) =
      (∫ ω, M j ω^2 ∂P) - (∫ ω, M i ω^2 ∂P) := by
  have hc := hM.condExp_ae_eq hij
  have hvar := condVar_ae_eq_condExp_sq_sub_sq_condExp (F.le i) (hL2 j)
  have hc2 : (fun ω ↦ ((P[M j | F i]) ω)^2) =ᵐ[P] (M i)^2 := by
    filter_upwards [hc] with ω hω; simp [hω]
  have hr : (fun ω ↦ (M j ω - M i ω)^2) =ᵐ[P]
      (M j - P[M j | F i])^2 := by
    filter_upwards [hc] with ω hω; simp [hω]
  calc
    (∫ ω, (M j ω - M i ω)^2 ∂P) = ∫ ω, ((M j - P[M j | F i])^2) ω ∂P :=
      integral_congr_ae hr
    _ = ∫ ω, condVar (F i) (M j) P ω ∂P := (integral_condExp (F.le i)).symm
    _ = ∫ ω, (P[(M j)^2 | F i]) ω - ((P[M j | F i]) ω)^2 ∂P := integral_congr_ae hvar
    _ = (∫ ω, M j ω^2 ∂P) - (∫ ω, M i ω^2 ∂P) := by
      rw [integral_sub integrable_condExp (((hL2 j).condExp (by norm_num) (m := F i)).integrable_sq)]
      rw [integral_condExp (F.le i), integral_congr_ae hc2]
      rfl



/-- The L² error of a one-step predictor plus its conditional-mean shift
is the full one-step squared displacement. -/
theorem prediction_isometry (P : Measure Ω) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hYm : StronglyMeasurable[m] Y) :
    (∫ ω, (X ω - (P[X | m]) ω)^2 ∂P) +
      (∫ ω, ((P[X | m]) ω - Y ω)^2 ∂P) = ∫ ω, (X ω - Y ω)^2 ∂P := by
  have hc : P[X-Y | m] =ᵐ[P] P[X | m] - Y := by
    simpa only [condExp_of_stronglyMeasurable hm hYm (hY.integrable (by norm_num))] using
      (condExp_sub (hX.integrable (by norm_num)) (hY.integrable (by norm_num)) m)
  have hr : (fun ω ↦ (X ω - (P[X | m]) ω)^2) =ᵐ[P]
      (X - Y - P[X-Y | m])^2 := by
    filter_upwards [hc] with ω h
    simp [h,sub_sub_sub_cancel_right]
  have hc2 : (fun ω ↦ ((P[X | m]) ω - Y ω)^2) =ᵐ[P] P[X-Y | m]^2 := by
    filter_upwards [hc] with ω h; simp [h]
  have hsub := hX.sub hY
  have hi : Integrable ((P[X-Y | m])^2) P :=
    (hsub.condExp (by norm_num) (m := m)).integrable_sq
  calc
    _ = (∫ ω, condVar m (X-Y) P ω ∂P) + ∫ ω, ((P[X-Y | m])^2) ω ∂P := by
      rw [integral_congr_ae hr, integral_congr_ae hc2]
      congr 1
      exact (integral_condExp hm).symm
    _ = (∫ ω, (P[(X-Y)^2 | m]) ω - ((P[X-Y | m]) ω)^2 ∂P) +
          ∫ ω, ((P[X-Y | m])^2) ω ∂P := by
      congr 1
      exact integral_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp hm hsub)
    _ = _ := by
      rw [integral_sub (f := (P[(X-Y)^2 | m]))
        (g := fun ω ↦ ((P[X-Y | m]) ω)^2) integrable_condExp hi, integral_condExp hm]
      simp

/-- The innovation sum of an adapted process. -/
noncomputable def innovations (P : Measure Ω) (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | n+1 => innovations P F X n + (X (n+1) - P[X (n+1) | F n])

private lemma innovations_succ (P : Measure Ω) (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    innovations P F X (n+1) ω = innovations P F X n ω +
      (X (n+1) ω - (P[X (n+1) | F n]) ω) := rfl

theorem innovations_memLp (P : Measure Ω) (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hL2 : ∀ i, MemLp (X i) 2 P) (n : ℕ) :
    MemLp (innovations P F X n) 2 P := by
  induction n with
  | zero => exact MemLp.zero
  | succ n ih =>
      exact ih.add ((hL2 (n+1)).sub ((hL2 (n+1)).condExp (by norm_num) (m := F n)))

theorem innovations_martingale (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted F X) (hL2 : ∀ i, MemLp (X i) 2 P) :
    Martingale (innovations P F X) F P := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      exact (ih.mono (F.mono n.le_succ)).add ((hX (n+1)).sub
        (stronglyMeasurable_condExp.mono (F.mono n.le_succ)))
  · intro n
    exact (innovations_memLp P F X hL2 n).integrable (by norm_num)
  · intro i
    have heq : innovations P F X (i+1) - innovations P F X i =
        X (i+1) - P[X (i+1) | F i] := by
      funext ω
      simp only [Pi.sub_apply, innovations_succ]
      ring
    rw [heq]
    have hc : P[P[X (i+1) | F i] | F i] = P[X (i+1) | F i] :=
      condExp_of_stronglyMeasurable (F.le i) stronglyMeasurable_condExp integrable_condExp
    have hh := condExp_sub (g := P[X (i+1) | F i]) ((hL2 (i+1)).integrable (by norm_num))
      integrable_condExp (F i)
    rwa [hc,sub_self] at hh

/-- The terminal second moment of the innovation martingale is bounded by the
sum of the expected squared one-step displacements. -/
theorem innovation_variance_le (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted F X) (hL2 : ∀ i, MemLp (X i) 2 P) (n : ℕ) :
    (∫ ω, innovations P F X n ω ^ 2 ∂P) ≤
      ∑ i ∈ Finset.range n, ∫ ω, (X (i+1) ω-X i ω)^2 ∂P := by
  induction n with
  | zero => simp [innovations]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hm := innovations_martingale P F X hX hL2
    have hi := martingale_increment_isometry P F _ hm (innovations_memLp P F X hL2) n (n+1) n.le_succ
    have hid : (fun ω ↦ (innovations P F X (n+1) ω - innovations P F X n ω)^2) =
        (fun ω ↦ (X (n+1) ω-(P[X (n+1) | F n]) ω)^2) := by
      funext ω; rw [innovations_succ]; ring
    rw [hid] at hi
    have hproj := prediction_isometry P (F n) (F.le n) (X (n+1)) (X n)
      (hL2 (n+1)) (hL2 n) (hX n)
    have h0 := integral_nonneg (μ := P) (fun ω ↦ sq_nonneg ((P[X (n+1) | F n]) ω-X n ω))
    linarith



private lemma single_tail (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ)
    (hX : MemLp X 2 P) {z : ℝ} (hz : 0 < z) :
    P {ω | z ≤ |X ω|} ≤ ENNReal.ofReal ((∫ ω, X ω^2 ∂P)/z^2) := by
  let A := {ω | z^2 ≤ X ω^2}
  have hsub : {ω | z ≤ |X ω|} ⊆ A := by
    intro ω h
    exact (pow_le_pow_left₀ hz.le h 2).trans_eq (sq_abs _)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ sq_nonneg (X ω)) hX.integrable_sq (z^2)
  calc
    _ ≤ P A := measure_mono hsub
    _ = ENNReal.ofReal (P.real A) := (ofReal_measureReal (measure_ne_top P A)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| (le_div_iff₀ (sq_pos_of_pos hz)).mpr <|
      by simpa only [mul_comm (P.real A)] using hmark

private lemma forward_backward_identity (n : ℕ) (x q F B : ℕ → ℝ) (hF0 : F 0 = 0)
    (hf : ∀ k < n, F (k+1) - F k = x (k+1) - q k)
    (hb : ∀ i < n, B (i+1) - B i = x (n-(i+1)) - q (n-i)) (k : ℕ) (hk : k ≤ n) :
    2*(x k - x 0) = F k + B (n-k) - B n + (x k-q k) - (x 0-q 0) := by
  induction k with
  | zero => simp [hF0]
  | succ k ih =>
    have hh := ih (by omega)
    have hf' := hf k (by omega)
    have hb' := hb (n-(k+1)) (by omega)
    have he₁ : n-(k+1)+1=n-k := by omega
    have he₂ : n-(n-k)=k := by omega
    have he₃ : n-(n-(k+1))=k+1 := by omega
    rw [he₁,he₂,he₃] at hb'
    linarith

private def exceed (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) : Set Ω :=
  {ω | ∃ i ≤ n, t ≤ |X i ω|}

/-- A finite-horizon two-sided weak maximal bound. Reverse conditional means
on the given horizon equal forward conditional means at the same state.
Both filtrations and both expectations are with respect to the actual path
measure. The one-step moment bound is needed through index n. -/
theorem two_sided_maximal (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → ℝ)
    (F G : Filtration ℕ mΩ) (n : ℕ) (hn : 0 < n)
    (hF : StronglyAdapted F X) (hG : StronglyAdapted G (fun i ↦ X (n-i)))
    (hX : ∀ i, MemLp (X i) 2 P)
    (hmatch : ∀ i < n, P[X (n-(i+1)) | G i] =ᵐ[P] P[X ((n-i)+1) | F (n-i)])
    (A : ℝ) (hA : 0 ≤ A)
    (hstep : ∀ i ≤ n, (∫ ω, (X (i+1) ω-X i ω)^2 ∂P) ≤ A)
    (z : ℝ) (hz : 0<z) :
    P {ω | ∃ k ≤ n, z ≤ |X k ω-X 0 ω|} ≤ ENNReal.ofReal (64 * n * A / z^2) := by
  let W := fun i : ℕ ↦ X (n-i)
  let U := innovations P F X
  let V := innovations P G W
  let R := fun i (ω : Ω) ↦ X i ω - (P[X (i+1) | F i]) ω
  let t := z/4
  have ht : 0<t := by dsimp [t]; positivity
  have hW : ∀ i, MemLp (W i) 2 P := fun i ↦ hX _
  have hstepW (i : ℕ) (hi : i<n) : (∫ ω, (W (i+1) ω-W i ω)^2 ∂P) ≤ A := by
    let j := n-(i+1)
    have hji : j+1 = n-i := by dsimp [j]; omega
    have heq : (fun ω ↦ (W (i+1) ω-W i ω)^2) = (fun ω ↦ (X (j+1) ω-X j ω)^2) := by
      funext ω; dsimp only [W]; rw [hji]; dsimp [j]; ring
    rw [heq]; exact hstep j (Nat.sub_le ..)
  have hu : (∫ ω, U n ω ^ 2 ∂P) ≤ n * A := by
    refine (innovation_variance_le P F X hF hX n).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range n, A := Finset.sum_le_sum fun i hi ↦ hstep i (by simpa using (Finset.mem_range.mp hi).le)
      _ = _ := by simp
  have hv : (∫ ω, V n ω ^ 2 ∂P) ≤ n * A := by
    refine (innovation_variance_le P G W hG hW n).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range n, A := Finset.sum_le_sum fun i hi ↦ hstepW i (Finset.mem_range.mp hi)
      _ = _ := by simp
  have huP : P (exceed U n t) ≤ ENNReal.ofReal ((n*A)/t^2) :=
    (martingale_maximal_prob P F U (innovations_martingale P F X hF hX)
      (innovations_memLp P F X hX) n t ht).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hu (sq_nonneg t)))
  have hvP : P (exceed V n t) ≤ ENNReal.ofReal ((n*A)/t^2) :=
    (martingale_maximal_prob P G V (innovations_martingale P G W hG hW)
      (innovations_memLp P G W hW) n t ht).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg t)))
  have hRstep (i : ℕ) (hi : i ≤ n): (∫ ω, R i ω ^ 2 ∂P) ≤ A := by
    have hp := prediction_isometry P (F i) (F.le i) (X (i+1)) (X i)
      (hX _) (hX _) (hF _)
    have h0 := integral_nonneg (μ := P) (fun ω ↦ sq_nonneg (X (i+1) ω-(P[X (i+1) | F i]) ω))
    have heq : (fun ω ↦ R i ω ^ 2) = (fun ω ↦ ((P[X (i+1) | F i]) ω-X i ω)^2) := by
      funext ω; dsimp [R]; ring
    rw [heq]
    linarith [hstep i hi]
  have hrP : P (exceed R n t) ≤ ENNReal.ofReal (((n:ℝ)+1)*A / t^2) := by
    let events := fun i : ℕ ↦ {ω | t ≤ |R i ω|}
    have heq : exceed R n t = ⋃ i ∈ Finset.range (n+1), events i := by
      ext ω; simp [exceed,events]
    rw [heq]
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), P (events i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n+1), ENNReal.ofReal (A / t^2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hx : MemLp (R i) 2 P := (hX i).sub ((hX (i+1)).condExp (by norm_num) (m := F i))
        exact (single_tail P (R i) hx ht).trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (hRstep i (by simpa using hi)) (sq_nonneg t)))
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg hA (sq_nonneg t))]
        congr 1
        simp [mul_div_assoc]
  have hconditional : ∀ᵐ ω ∂P, ∀ i : ℕ, i < n →
      (P[W (i+1) | G i]) ω = (P[X ((n-i)+1) | F (n-i)]) ω := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i<n
    · exact (hmatch i hi).mono fun ω hω _ ↦ hω
    · exact ae_of_all P fun _ h ↦ (hi h).elim
  have hsub : {ω | ∃ k ≤ n, z ≤ |X k ω-X 0 ω|} ≤ᵐ[P]
      (exceed U n t ∪ (exceed V n t ∪ exceed R n t)) := by
    filter_upwards [hconditional] with ω hω
    rintro ⟨k,hk,hkz⟩
    by_contra hnone
    have hnodes (T : ℕ → Ω → ℝ) (h : ω ∉ exceed T n t) (i : ℕ) (hi : i ≤ n) :
        -t < T i ω ∧ T i ω < t := abs_lt.mp <| lt_of_not_ge (fun habs ↦ h ⟨i,hi,habs⟩)
    have hf := hnodes U (fun h ↦ hnone (Or.inl h)) k hk
    have hb := hnodes V (fun h ↦ hnone (Or.inr (Or.inl h))) (n-k) (Nat.sub_le ..)
    have hb' := hnodes V (fun h ↦ hnone (Or.inr (Or.inl h))) n le_rfl
    have hr := hnodes R (fun h ↦ hnone (Or.inr (Or.inr h))) k hk
    have hr' := hnodes R (fun h ↦ hnone (Or.inr (Or.inr h))) 0 n.zero_le
    have hid := forward_backward_identity n (fun i ↦ X i ω)
      (fun i ↦ (P[X (i+1) | F i]) ω) (fun i ↦ U i ω) (fun i ↦ V i ω) rfl
      (fun i _ ↦ by dsimp only [U]; rw [innovations_succ]; ring)
      (fun i hi ↦ by dsimp only [V]; rw [innovations_succ,hω i hi]; dsimp only [W]; ring) k hk
    change -t < X k ω - (P[X (k+1) | F k]) ω ∧ _ at hr
    change -t < X 0 ω - (P[X (0+1) | F 0]) ω ∧ _ at hr'
    have hx : |X k ω - X 0 ω| < z := by
      rw [abs_lt]
      constructor <;> dsimp only [R,t] at * <;>
        linarith [hf.1,hf.2,hb.1,hb.2,hb'.1,hb'.2,hr.1,hr.2,hr'.1,hr'.2]
    exact (not_lt.mpr hkz) hx
  have h₁ := (measure_mono_ae hsub).trans (measure_union_le _ _)
  have h₂ := (measure_union_le (exceed V n t) (exceed R n t)).trans (add_le_add hvP hrP)
  refine (h₁.trans (add_le_add huP h₂)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [t]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') hA]


/-- One horizon's forward and reverse filtrations, including the equality of
the one-step predictions at a common state. At a stationary reversible
Markov start these predictions are both the transition operator applied to
the observable, evaluated at that state. -/
def HasTwoSidedPredictions (P : Measure Ω) (Y : ℕ → Ω → S) : Prop :=
  ∀ n : ℕ, ∃ F G : Filtration ℕ mΩ,
    (∀ i, Measurable[F i] (Y i)) ∧
    (∀ i, Measurable[G i] (Y (n-i))) ∧
    ∀ (H : S → ℝ), Measurable H → (∃ B : ℝ, ∀ x, |H x| ≤ B) →
      ∀ i < n,
        P[(fun ω ↦ H (Y (n-(i+1)) ω)) | G i] =ᵐ[P]
          P[(fun ω ↦ H (Y ((n-i)+1) ω)) | F (n-i)]

/-- The stationary pair law and the two conditional prediction formulas
give the weak maximal inequality for every bounded measurable observable. -/
theorem weakMaximal_of_twoSidedPredictions
    (P : Measure Ω) [IsFiniteMeasure P] (Γ : Measure (S × S)) (Y : ℕ → Ω → S)
    (hpair : ∀ i, MeasurePreserving (fun ω ↦ (Y i ω,Y (i+1) ω)) P Γ)
    (hpred : HasTwoSidedPredictions P Y) : WeakMaximalInequality P Γ Y 64 := by
  intro H hH hbound n z hz
  obtain ⟨F,G,hF,hG,hm⟩ := hpred n
  let X := fun i ω ↦ H (Y i ω)
  have ha : StronglyAdapted F X := fun i ↦ (hH.comp (hF i)).stronglyMeasurable
  have hb : StronglyAdapted G (fun i ↦ X (n-i)) := fun i ↦ (hH.comp (hG i)).stronglyMeasurable
  have hX : ∀ i, MemLp (X i) 2 P := by
    obtain ⟨B,hB⟩ := hbound
    intro i
    refine MemLp.of_bound ((ha i).mono (F.le i)).aestronglyMeasurable B ?_
    exact ae_of_all P fun ω ↦ by simpa [X,Real.norm_eq_abs] using hB (Y i ω)
  let a := fun i ↦ ∫ ω, (X (i+1) ω-X i ω)^2 ∂P
  have ha0 (i : ℕ) : 0 ≤ a i := integral_nonneg fun _ ↦ sq_nonneg _
  have he (i : ℕ) : ENNReal.ofReal (a i) = edgeEnergy Γ H := by
    unfold a
    refine (ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ (X (i+1) ω-X i ω)^2)
      ((hX (i+1)).sub (hX i)).integrable_sq (ae_of_all P (fun ω ↦ sq_nonneg _))).trans ?_
    unfold edgeEnergy
    exact (hpair i).lintegral_comp (f := fun p : S × S ↦ ENNReal.ofReal ((H p.2-H p.1)^2))
      (by fun_prop)
  have hstep (i : ℕ) : a i = a 0 := by
    have hh := congrArg ENNReal.toReal ((he i).trans (he 0).symm)
    simpa [ENNReal.toReal_ofReal (ha0 i), ENNReal.toReal_ofReal (ha0 0)] using hh
  by_cases hn : n=0
  · subst n
    simp [not_le_of_gt hz]
  have h := two_sided_maximal P X F G n (Nat.pos_of_ne_zero hn) ha hb hX
    (hm H hH hbound) (a 0) (ha0 0) (fun i _ ↦ (hstep i).le) z hz
  refine h.trans_eq ?_
  rw [← he 0]
  have hf : (64:ℝ) * n * a 0 / z^2 = (64 * ((n:ℝ) / z^2)) * a 0 := by ring
  rw [hf,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Full-sequence, almost-sure subdiffusivity for a finite-energy observable
on a path law with stationary edges and matching forward/reverse conditional
predictions. The observable can be unbounded and need not be square integrable. -/
theorem finite_energy_overshoot_of_twoSidedPredictions
    (P : Measure Ω) [IsFiniteMeasure P] (Γ : Measure (S × S)) (Y : ℕ → Ω → S)
    (hpair : ∀ i, MeasurePreserving (fun ω ↦ (Y i ω,Y (i+1) ω)) P Γ)
    (hpred : HasTwoSidedPredictions P Y) (v : S → ℝ) (hv : Measurable v)
    (henergy : edgeEnergy Γ v ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ pathMaximum (fun k ↦ v (Y k ω)) n / Real.sqrt n)
      atTop (𝓝 0) :=
  finite_energy_overshoot_of_maximal P Γ Y 64
    (weakMaximal_of_twoSidedPredictions P Γ Y hpair hpred) v hv henergy

end QuenchedKV.Maximal

open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget Preorder
open scoped ENNReal Topology ProbabilityTheory
namespace QuenchedKV.Maximal
variable {S : Type*} [MeasurableSpace S]

private def window (a b : ℕ) (ω : ℕ → S) (i : ℕ) : S :=
  ω (min (a+i) b)

private lemma measurable_window (a b : ℕ) : Measurable (window (S:=S) a b) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private def attach (t : ℕ) (p : ℕ → S) (y : S) (r : ℕ) : S :=
  if r ≤ t then p r else y

private lemma measurable_attach (t : ℕ) :
    Measurable (fun z : (ℕ → S) × S ↦ attach t z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i≤t
  · simpa only [attach,ite_eq_left hi, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
  · simpa only [attach,ite_eq_right hi] using (measurable_snd : Measurable (Prod.snd : (ℕ → S) × S → S))

omit [MeasurableSpace S] in
private lemma attach_window (a t : ℕ) (ω : ℕ → S) :
    attach t (window a (a+t) ω) (ω (a+t+1)) = window a (a+(t+1)) ω := by
  funext i
  by_cases hi : i≤t <;> simp [attach, window, hi] <;> congr 1 <;> omega

private def readWindow (a b : ℕ) (p : (↥(Finset.Iic b) → S)) (i : ℕ) : S :=
  p ⟨min (a+i) b,Finset.mem_Iic.mpr (min_le_right ..)⟩

private lemma measurable_readWindow (a b : ℕ) : Measurable (readWindow (S:=S) a b) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private def reverseFiltration (n : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) where
  seq i := MeasurableSpace.comap (window (n-i) n) MeasurableSpace.pi
  mono' := by
    intro i j hij
    let r : (ℕ → S) → (ℕ → S) := fun p l ↦ p (((n-i)-(n-j))+l)
    have mr : Measurable r := Measurable.of_eval fun l ↦ measurable_pi_apply _
    have he : window (S:=S) (n-i) n = r ∘ window (n-j) n := by
      funext ω l
      dsimp [r,window]
      congr 2
      omega
    dsimp only
    rw [he,←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono mr.comap_le
  le' i := (measurable_window _ _).comap_le

private lemma measurable_revCoord (n i : ℕ) :
    Measurable[reverseFiltration (S:=S) n i] (fun ω : ℕ → S ↦ ω (n-i)) := by
  have h := (measurable_pi_apply (X := fun _ : ℕ ↦ S) 0).comp
    (comap_measurable (window (S:=S) (n-i) n))
  change Measurable[MeasurableSpace.comap (window (n-i) n) _] _
  simpa only [Function.comp_def,window,Nat.add_zero,min_eq_left (Nat.sub_le ..)] using h

private lemma bounded_memLp₂ {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsFiniteMeasure ν]
    (q : D → ℝ) (mq : Measurable q) (B : ℝ) (hq : ∀ p, |q p|≤B) : MemLp q 2 ν :=
  MemLp.of_bound mq.aestronglyMeasurable B (ae_of_all ν fun x ↦ by simpa [Real.norm_eq_abs] using hq x)

private lemma row_bound (K : Kernel S S) [IsMarkovKernel K] (x : S) (q : S → ℝ) (B : ℝ)
    (hq : ∀ y, |q y| ≤ B) : |∫ y, q y ∂K x| ≤ B := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (ae_of_all (K x) fun y ↦ (show ‖q y‖ ≤ B by simpa [Real.norm_eq_abs] using hq y))

private lemma mul_cond_for_integral {D : Type*} [mD : MeasurableSpace D]
    (P : Measure D) [IsFiniteMeasure P] (m : MeasurableSpace D) (hm : m≤mD)
    (U V W : D → ℝ) (mU : StronglyMeasurable[m] U) (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hh : P[V | m] =ᵐ[P] W) : (∫ ω, U ω*V ω ∂P) = ∫ ω, U ω*W ω ∂P := by
  calc
    _ = ∫ ω, (P[U * V | m]) ω ∂P := (integral_condExp hm).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left mU (hU.integrable_mul hV)
        (hV.integrable (by norm_num)), hh] with x hp hv
      exact hp.trans (congrArg (U x * ·) hv)

variable (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]

private lemma condExp_history_next (k : ℕ) (U : ((↥(Finset.Iic k) → S) × S) → ℝ)
    (mU : Measurable U)
    (hi : Integrable (fun ω : ℕ → S ↦ U (frestrictLe k ω,ω (k+1))) (pathLaw K μ)) :
    (pathLaw K μ)[fun ω : ℕ → S ↦ U (frestrictLe k ω,ω (k+1)) | Filtration.piLE k] =ᵐ[pathLaw K μ]
        fun ω ↦ ∫ y, U (frestrictLe k ω,y) ∂K (ω k) := by
  exact QuenchedKV.PathKernel.condExp_history K μ k U mU hi

private noncomputable def removeLast (K : Kernel S S) (t : ℕ) (g : (ℕ → S) → ℝ)
    (p : ℕ → S) : ℝ :=
  ∫ y, g (attach t p y) ∂K (p t)

private lemma measurable_removeLast (t : ℕ) (g : (ℕ → S) → ℝ) (mg : Measurable g) :
    Measurable (removeLast K t g) := by
  let L := K.comap (fun p : ℕ → S ↦ p t) (measurable_pi_apply t)
  exact ((mg.comp (measurable_attach t)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := L)).measurable

private lemma condExp_removeLast (a t : ℕ) (g : (ℕ → S) → ℝ) (mg : Measurable g)
    (B : ℝ) (hg : ∀ p, |g p| ≤ B) :
    (pathLaw K μ)[fun ω ↦ g (window a (a+(t+1)) ω) | Filtration.piLE (a+t)] =ᵐ[pathLaw K μ]
      fun ω ↦ removeLast K t g (window a (a+t) ω) := by
  let k := a+t
  let U : ((↥(Finset.Iic k) → S) × S) → ℝ := fun z ↦ g (attach t (readWindow a k z.1) z.2)
  have mU : Measurable U :=
    (mg.comp (measurable_attach t)).comp (((measurable_readWindow a k).comp measurable_fst).prodMk measurable_snd)
  have he (ω : ℕ → S) : U (frestrictLe k ω,ω (k+1)) = g (window a (a+(t+1)) ω) :=
    congrArg g (attach_window a t ω)
  have hi : Integrable (fun ω : ℕ → S ↦ U (frestrictLe k ω,ω (k+1))) (pathLaw K μ) := by
    refine (bounded_memLp₂ _ _ (mU.comp ((measurable_frestrictLe k).prodMk (measurable_pi_apply _))) B ?_).integrable (by norm_num)
    exact fun ω ↦ hg _
  have hh := condExp_history_next K μ k U mU hi
  have he' : (fun ω : ℕ → S ↦ U (frestrictLe k ω,ω (k+1))) = (fun ω ↦ g (window a (a+(t+1)) ω)) := funext he
  rw [he'] at hh
  refine hh.trans (ae_of_all _ fun ω ↦ ?_)
  dsimp only [removeLast,window]
  rw [min_self]
  rfl

omit [IsMarkovKernel K] in
private lemma rowMeas (H : S → ℝ) (mH : Measurable H) :
    Measurable (fun x ↦ ∫ y, H y ∂K x) :=
  (mH.stronglyMeasurable.integral_kernel (κ:=K)).measurable

private lemma edge_swap_int (hinv : K ∘ₘ μ = μ) (hrev : K.IsReversible μ) (j : ℕ)
    (f : S × S → ℝ) (mf : Measurable f) :
    (∫ ω : ℕ → S, f (ω j,ω (j+1)) ∂pathLaw K μ) =
      ∫ ω : ℕ → S, f (ω (j+1),ω j) ∂pathLaw K μ := by
  let e : (ℕ → S) → S × S := fun ω ↦ (ω j,ω (j+1))
  have me : Measurable e := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have he := PathKernel.edge_stationary K μ hinv j
  have hs := KernelOperator.swap_invariant K μ hrev
  have ms : Measurable (Prod.swap ∘ e) := measurable_swap.comp me
  have hre : (pathLaw K μ).map (Prod.swap ∘ e) = (pathLaw K μ).map e := by
    rw [←Measure.map_map measurable_swap me, show (pathLaw K μ).map e = μ ⊗ₘ K from he,hs]
  calc
    _ = ∫ p, f p ∂(pathLaw K μ).map e := (integral_map me.aemeasurable mf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(pathLaw K μ).map (Prod.swap ∘ e) := by rw [hre]
    _ = _ := integral_map ms.aemeasurable mf.aestronglyMeasurable

private lemma base_backward (hinv : K ∘ₘ μ = μ) (hrev : K.IsReversible μ) (j : ℕ)
    (H f : S → ℝ) (mH : Measurable H) (mf : Measurable f)
    (B C : ℝ) (hH : ∀ x, |H x|≤B) (hf : ∀ x, |f x|≤C) :
    (∫ ω : ℕ → S, H (ω j)*f (ω (j+1)) ∂pathLaw K μ) =
      ∫ ω : ℕ → S, (∫ y, H y ∂K (ω (j+1)))*f (ω (j+1)) ∂pathLaw K μ := by
  let L := pathLaw K μ
  let V := fun ω : ℕ → S ↦ H (ω (j+1))
  let U := fun ω : ℕ → S ↦ f (ω j)
  let h := fun x ↦ ∫ y, H y ∂K x
  have hV : MemLp V 2 L := bounded_memLp₂ L V (mH.comp (measurable_pi_apply _)) B (fun ω ↦ hH _)
  have hU : MemLp U 2 L := bounded_memLp₂ L U (mf.comp (measurable_pi_apply _)) C (fun ω ↦ hf _)
  have mU := (mf.comp (PathKernel.measurable_coord_past (S:=S) (i:=j) (n:=j) le_rfl)).stronglyMeasurable
  have hh := PathKernel.condExp_edge K μ j (fun p ↦ H p.2) (mH.comp measurable_snd) (hV.integrable (by norm_num))
  have hind := mul_cond_for_integral L (Filtration.piLE j) (Filtration.piLE.le j) U V (fun ω ↦ h (ω j)) mU hU hV hh
  have me : Measurable (fun x ↦ h x*f x) := (rowMeas K H mH).mul mf
  have hm (i : ℕ) : (∫ ω : ℕ → S, h (ω i)*f (ω i) ∂L) = ∫ x, h x*f x ∂μ := by
    have hx := (integral_map (μ := L) (measurable_pi_apply i).aemeasurable me.aestronglyMeasurable).symm
    rw [show L.map (fun ω ↦ ω i) = μ from PathKernel.coord_stationary K μ hinv i] at hx
    exact hx
  calc
    _ = ∫ ω : ℕ → S, H (ω (j+1))*f (ω j) ∂L :=
      edge_swap_int K μ hinv hrev j (fun p ↦ H p.1*f p.2) ((mH.comp measurable_fst).mul (mf.comp measurable_snd))
    _ = ∫ ω, h (ω j)*f (ω j) ∂L := by simpa only [U,V,mul_comm] using hind
    _ = _ := (hm j).trans (hm (j+1)).symm


/-- Detailed balance gives the backward prediction tested against each bounded
measurable function of any finite future. Successive conditioning deletes the
last future coordinate without any approximation of the bounded test. -/
private lemma backward_times_future (hinv : K ∘ₘ μ = μ) (hrev : K.IsReversible μ) (j : ℕ)
    (H : S → ℝ) (mH : Measurable H) (B : ℝ) (hH : ∀ x, |H x|≤B) (t : ℕ)
    (g : (ℕ → S) → ℝ) (mg : Measurable g) (C : ℝ) (hg : ∀ p, |g p|≤C) :
    (∫ ω : ℕ → S, H (ω j)*g (window (j+1) ((j+1)+t) ω) ∂pathLaw K μ) =
      ∫ ω : ℕ → S, (∫ y, H y ∂K (ω (j+1)))*g (window (j+1) ((j+1)+t) ω) ∂pathLaw K μ := by
  induction t generalizing g with
  | zero =>
    let f := fun x : S ↦ g (fun _ : ℕ ↦ x)
    have mf : Measurable f := mg.comp (Measurable.of_eval fun _ ↦ measurable_id)
    have hw (ω : ℕ → S) : window (j+1) ((j+1)+0) ω = fun _ ↦ ω (j+1) := by
      funext i; dsimp [window]; rw [min_eq_right (by omega)]
    simp_rw [hw]
    exact base_backward K μ hinv hrev j H f mH mf B C hH (fun x ↦ hg _)
  | succ t ih =>
    let L := pathLaw K μ
    let a := j+1
    let k := a+t
    let W := fun ω : ℕ → S ↦ g (window a (a+(t+1)) ω)
    let g' := removeLast K t g
    let W' := fun ω : ℕ → S ↦ g' (window a k ω)
    let q := fun x ↦ ∫ y, H y ∂K x
    have mq := rowMeas K H mH
    have mHj : Measurable[Filtration.piLE k] (fun ω : ℕ → S ↦ H (ω j)) :=
      mH.comp (PathKernel.measurable_coord_past (by dsimp [k,a]; omega))
    have mqa : Measurable[Filtration.piLE k] (fun ω : ℕ → S ↦ q (ω a)) :=
      mq.comp (PathKernel.measurable_coord_past (Nat.le_add_right a t))
    have hHj := bounded_memLp₂ L (fun ω : ℕ → S ↦ H (ω j)) (mH.comp (measurable_pi_apply _)) B (fun ω ↦ hH _)
    have hqa := bounded_memLp₂ L (fun ω : ℕ → S ↦ q (ω a)) (mq.comp (measurable_pi_apply _)) B
      (fun ω ↦ row_bound K _ H B hH)
    have hW := bounded_memLp₂ L W (mg.comp (measurable_window _ _)) C (fun ω ↦ hg _)
    have hC := condExp_removeLast K μ a t g mg C hg
    have h1 := mul_cond_for_integral L (Filtration.piLE k) (Filtration.piLE.le k) _ W W' mHj.stronglyMeasurable hHj hW hC
    have h2 := mul_cond_for_integral L (Filtration.piLE k) (Filtration.piLE.le k) _ W W' mqa.stronglyMeasurable hqa hW hC
    have h3 := ih g' (measurable_removeLast K t g mg) (fun p ↦ row_bound K (p t) (fun y ↦ g (attach t p y)) C (fun y ↦ hg _))
    exact h1.trans (h3.trans h2.symm)

private lemma backward_prediction (hinv : K ∘ₘ μ = μ) (hrev : K.IsReversible μ)
    (n i : ℕ) (hi : i<n) (H : S → ℝ) (mH : Measurable H) (B : ℝ) (hH : ∀ x, |H x|≤B) :
    (pathLaw K μ)[fun ω : ℕ → S ↦ H (ω (n-(i+1))) | reverseFiltration n i] =ᵐ[pathLaw K μ]
      fun ω ↦ ∫ y, H y ∂K (ω (n-i)) := by
  let L := pathLaw K μ
  let j := n-(i+1)
  let a := n-i
  let w := window (S:=S) a n
  let q := fun x ↦ ∫ y, H y ∂K x
  have ha : j+1=a := by dsimp [j,a]; omega
  have hn : a+i=n := by dsimp [a]; omega
  have mq := rowMeas K H mH
  have mqa := mq.comp (measurable_revCoord (S:=S) n i)
  have hHj := bounded_memLp₂ L (fun ω : ℕ → S ↦ H (ω j)) (mH.comp (measurable_pi_apply _)) B (fun ω ↦ hH _)
  have hqa := bounded_memLp₂ L (fun ω : ℕ → S ↦ q (ω a)) (mq.comp (measurable_pi_apply _)) B
    (fun ω ↦ row_bound K _ H B hH)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((reverseFiltration n).le i) (hHj.integrable (by norm_num))
  · exact fun _ _ _ ↦ (hqa.integrable (by norm_num)).integrableOn
  · intro s hs _
    have mpre : MeasurableSet s := (reverseFiltration n).le i s hs
    obtain ⟨T,mT,hT⟩ := hs
    let g : (ℕ → S) → ℝ := T.indicator (fun _ ↦ 1)
    have mg : Measurable g := measurable_const.indicator mT
    have hgb (p : ℕ → S) : |g p| ≤ 1 := by
      by_cases hp : p∈T <;> simp [g,hp]
    have h := backward_times_future K μ hinv hrev j H mH B hH i g mg 1 hgb
    rw [ha,hn] at h
    have hw (ω : ℕ → S) : ω∈s ↔ w ω∈T := by rw [←hT]; rfl
    have hd (V : (ℕ → S) → ℝ) : (fun ω ↦ V ω*g (window a n ω)) = s.indicator V := by
      funext ω
      by_cases hω : ω∈s
      · have ht : window a n ω ∈ T := (hw ω).mp hω
        simp [g,hω,ht]
      · have ht : window a n ω ∉ T := fun ht ↦ hω ((hw ω).mpr ht)
        simp [g,hω,ht]
    have h' : (∫ ω, (fun ω' : ℕ → S ↦ H (ω' j)) ω * g (window a n ω) ∂L) =
      ∫ ω, (fun ω' : ℕ → S ↦ q (ω' a)) ω * g (window a n ω) ∂L := h
    rw [hd,hd,integral_indicator mpre,integral_indicator mpre] at h'
    exact h'.symm
  · exact mqa.stronglyMeasurable.aestronglyMeasurable


/-- The canonical stationary reversible Markov path has matching one-step
predictions in its forward filtration and every finite-horizon reverse filtration. -/
theorem reversible_twoSidedPredictions (hinv : K ∘ₘ μ = μ) (hrev : K.IsReversible μ) :
    HasTwoSidedPredictions (pathLaw K μ) (fun i (ω : ℕ → S) ↦ ω i) := by
  intro n
  refine ⟨Filtration.piLE, reverseFiltration n, fun i ↦ PathKernel.measurable_coord_past le_rfl,
    measurable_revCoord n, ?_⟩
  intro H mH hB i hi
  obtain ⟨B,hH⟩ := hB
  have hf := PathKernel.condExp_edge K μ (n-i) (fun p ↦ H p.2) (mH.comp measurable_snd)
    ((bounded_memLp₂ (pathLaw K μ) _ (mH.comp (measurable_pi_apply ((n-i)+1))) B
      (fun ω ↦ hH _)).integrable (by norm_num))
  exact (backward_prediction K μ hinv hrev n i hi H mH B hH).trans hf.symm

/-- The reversible weak maximal bound, now stated solely in terms of the
kernel, its stationary reversible distribution and its canonical path law. -/
theorem reversible_weakMaximal (hinv : K ∘ₘ μ = μ) (hrev : K.IsReversible μ) :
    WeakMaximalInequality (pathLaw K μ) (μ ⊗ₘ K) (fun i (ω : ℕ → S) ↦ ω i) 64 :=
  weakMaximal_of_twoSidedPredictions _ _ _ (fun i ↦
    ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)), PathKernel.edge_stationary K μ hinv i⟩)
    (reversible_twoSidedPredictions K μ hinv hrev)

/-- Stationary finite-energy overshoot for the actual canonical Markov path.
No square-integrability assumption on the observable, aperiodicity or
ergodicity hypothesis is needed. -/
theorem reversible_finite_energy_overshoot (hrev : K.IsReversible μ)
    (v : S → ℝ) (hv : Measurable v) (henergy : edgeEnergy (μ ⊗ₘ K) v ≠ ∞) :
    ∀ᵐ ω ∂pathLaw K μ, Tendsto (fun n : ℕ ↦ pathMaximum (fun k ↦ v (ω k)) n / Real.sqrt n)
      atTop (𝓝 0) :=
  finite_energy_overshoot_of_maximal _ _ _ 64
    (reversible_weakMaximal K μ hrev.invariant hrev) v hv henergy


/-- Detailed balance alone supplies the stationary weak maximal estimate. -/
theorem reversible_weak_maximal (hrev : K.IsReversible μ) :
    WeakMaximalInequality (pathLaw K μ) (μ ⊗ₘ K) (fun i (ω : ℕ → S) ↦ ω i) 64 :=
  reversible_weakMaximal K μ hrev.invariant hrev

/-- Symmetry of the stationary edge law is the rectangle form of detailed balance. -/
theorem isReversible_of_swap (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) : K.IsReversible μ := by
  intro s t ms mt
  have he : Prod.swap ⁻¹' (t ×ˢ s) = s ×ˢ t := by ext z; exact and_comm
  have e := congrArg (fun ν : Measure (S × S) ↦ ν (t ×ˢ s)) hs
  rw [Measure.map_apply measurable_swap (mt.prod ms),he,Measure.compProd_apply_prod ms mt,
    Measure.compProd_apply_prod mt ms] at e
  exact e

theorem weak_maximal_of_swap (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) :
    WeakMaximalInequality (pathLaw K μ) (μ ⊗ₘ K) (fun i (ω : ℕ → S) ↦ ω i) 64 :=
  reversible_weak_maximal K μ (isReversible_of_swap K μ hs)

end QuenchedKV.Maximal
end PartMaximal

section PartOccupation
open MeasureTheory Filter
open scoped ENNReal Topology

namespace QuenchedKV.Occupation

/-! The integral lemmas below concern actual Bochner integrals.  In the application,
`μ` in `one_step_energy_identity` is the transition probability from a fixed state.
The measure in `integral_cauchy_schwarz` can be the occupation edge measure. -/

theorem one_step_energy_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → ℝ) (c : ℝ)
    (hv : Integrable v μ) (hv2 : Integrable (fun y ↦ v y ^ 2) μ) :
    (∫ y, (v y - c) ^ 2 ∂μ) =
      (∫ y, v y ^ 2 ∂μ) - c ^ 2 + 2 * c * (c - ∫ y, v y ∂μ) := by
  have heq : (fun y ↦ (v y - c) ^ 2) =
      (fun y ↦ (v y ^ 2 - (2 * c) * v y) + c ^ 2) := by
    funext y
    ring
  rw [heq, integral_add (f := fun y ↦ v y ^ 2 - (2 * c) * v y)
    (g := fun _ ↦ c ^ 2) (hv2.sub (hv.const_mul (2 * c))) (integrable_const _),
    integral_sub hv2 (hv.const_mul (2 * c)), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem one_step_divergence_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v a : Ω → ℝ) (c h : ℝ)
    (ha : Integrable a μ) (hva : Integrable (fun y ↦ v y * a y) μ)
    (hdiv : (∫ y, a y ∂μ) = -h) :
    2 * c * h =
      (∫ y, a y * (v y - c) ∂μ) - (∫ y, (c + v y) * a y ∂μ) := by
  have h₁ : (fun y ↦ a y * (v y - c)) =
      (fun y ↦ v y * a y - c * a y) := by
    funext y
    ring
  have h₂ : (fun y ↦ (c + v y) * a y) =
      (fun y ↦ c * a y + v y * a y) := by
    funext y
    ring
  rw [h₁, h₂, integral_sub hva (ha.const_mul c),
    integral_add (ha.const_mul c) hva, integral_const_mul, hdiv]
  ring

theorem one_step_resolvent_energy_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v a : Ω → ℝ) (c h lam : ℝ)
    (hv : Integrable v μ) (hv2 : Integrable (fun y ↦ v y ^ 2) μ)
    (ha : Integrable a μ) (hva : Integrable (fun y ↦ v y * a y) μ)
    (hdiv : (∫ y, a y ∂μ) = -h)
    (hres : c - (∫ y, v y ∂μ) = h - lam * c) :
    (∫ y, (v y - c) ^ 2 ∂μ) =
      (∫ y, v y ^ 2 ∂μ) - c ^ 2 - (∫ y, (c + v y) * a y ∂μ) +
        (∫ y, a y * (v y - c) ∂μ) - 2 * lam * c ^ 2 := by
  rw [one_step_energy_identity μ v c hv hv2, hres]
  have hd := one_step_divergence_identity μ v a c h ha hva hdiv
  nlinarith [hd]

theorem integral_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a d : Ω → ℝ) (ha : MemLp a 2 μ) (hd : MemLp d 2 μ) :
    (∫ y, a y * d y ∂μ) ≤
      Real.sqrt ((∫ y, a y ^ 2 ∂μ) * (∫ y, d y ^ 2 ∂μ)) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq
    (show MemLp a (ENNReal.ofReal (2 : ℝ)) μ by simpa using ha)
    (show MemLp d (ENNReal.ofReal (2 : ℝ)) μ by simpa using hd)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at hholder
  have hmono : (∫ y, a y * d y ∂μ) ≤ (∫ y, ‖a y‖ * ‖d y‖ ∂μ) := by
    apply integral_mono (ha.integrable_mul hd) (ha.norm.integrable_mul hd.norm)
    intro y
    change a y * d y ≤ |a y| * |d y|
    simpa only [Real.norm_eq_abs, abs_mul] using le_abs_self (a y * d y)
  calc
    (∫ y, a y * d y ∂μ) ≤ (∫ y, ‖a y‖ * ‖d y‖ ∂μ) := hmono
    _ ≤ Real.sqrt (∫ y, a y ^ 2 ∂μ) * Real.sqrt (∫ y, d y ^ 2 ∂μ) := by
      simpa only [Real.norm_eq_abs] using hholder
    _ = Real.sqrt ((∫ y, a y ^ 2 ∂μ) * (∫ y, d y ^ 2 ∂μ)) := by
      rw [Real.sqrt_mul (integral_nonneg (fun y ↦ sq_nonneg (a y)))]

theorem integral_square_difference_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a d : Ω → ℝ) (ha : MemLp a 2 μ) (hd : MemLp d 2 μ) :
    (∫ y, (a y - d y) ^ 2 ∂μ) + (∫ y, d y ^ 2 ∂μ) =
      (∫ y, a y ^ 2 ∂μ) - 2 * (∫ y, a y * d y ∂μ) +
        2 * (∫ y, d y ^ 2 ∂μ) := by
  have heq : (fun y ↦ (a y - d y) ^ 2) =
      (fun y ↦ (a y ^ 2 - 2 * (a y * d y)) + d y ^ 2) := by
    funext y
    ring
  rw [heq, integral_add (f := fun y ↦ a y ^ 2 - 2 * (a y * d y))
    (g := fun y ↦ d y ^ 2)
    (ha.integrable_sq.sub ((ha.integrable_mul hd).const_mul 2)) hd.integrable_sq,
    integral_sub (f := fun y ↦ a y ^ 2) (g := fun y ↦ 2 * (a y * d y))
      ha.integrable_sq ((ha.integrable_mul hd).const_mul 2),
    integral_const_mul]
  ring

/-- Exact strengthened identity: the two square energies on the left are
nonnegative, allowing either energy to be bounded without a second application
of Cauchy--Schwarz. -/
theorem one_step_squared_residual_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v a : Ω → ℝ) (c h lam : ℝ)
    (hv : MemLp v 2 μ) (ha : MemLp a 2 μ)
    (hdiv : (∫ y, a y ∂μ) = -h)
    (hres : c - (∫ y, v y ∂μ) = h - lam * c) :
    (∫ y, (a y - (v y - c)) ^ 2 ∂μ) + (∫ y, (v y - c) ^ 2 ∂μ) =
      (∫ y, a y ^ 2 ∂μ) + 2 *
        ((∫ y, v y ^ 2 ∂μ) - c ^ 2 -
          (∫ y, (c + v y) * a y ∂μ) - 2 * lam * c ^ 2) := by
  have hd : MemLp (fun y ↦ v y - c) 2 μ := hv.sub (memLp_const c)
  have hs := integral_square_difference_identity μ a (fun y ↦ v y - c) ha hd
  have he := one_step_resolvent_energy_identity μ v a c h lam
    (MemLp.integrable (by norm_num) hv) hv.integrable_sq
    (MemLp.integrable (by norm_num) ha) (hv.integrable_mul ha) hdiv hres
  linarith

/-- The scalar consequence of the occupation Cauchy--Schwarz estimate.
It avoids extracting a bounded subsequence or explicitly solving a quadratic. -/
theorem quadratic_bound {E K δ : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (h : E ≤ δ + Real.sqrt (K * E)) : E ≤ K + 2 * δ := by
  have hs : Real.sqrt (K * E) ≤ (K + E) / 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_nonneg (K - E)]
  linarith

/-- The precise eventual-bound form of the pointwise limsup conclusion. -/
theorem eventually_quadratic_bound (E K D : ℕ → ℝ) (L : ℝ)
    (hE : ∀ n, 0 ≤ E n) (hK : ∀ n, 0 ≤ K n)
    (hineq : ∀ n, E n ≤ D n + Real.sqrt (K n * E n))
    (hKt : Tendsto K atTop (nhds L)) (hDt : Tendsto D atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, E n ≤ L + ε := by
  have hbound : Tendsto (fun n ↦ K n + 2 * D n) atTop (nhds L) := by
    convert hKt.add (tendsto_const_nhds.mul hDt) using 1; simp
  intro ε hε
  have hevent : ∀ᶠ n in atTop, K n + 2 * D n < L + ε :=
    (tendsto_order.1 hbound).2 _ (lt_add_of_pos_right L hε)
  filter_upwards [hevent] with n hn
  exact (quadratic_bound (hE n) (hK n) (hineq n)).trans (le_of_lt hn)

/-- An occupation integral identity yields the fixed-start quadratic estimate.
`D` is the telescoped endpoint term minus the averaged weighted divergence;
the final integral is the nonnegative resolvent killing term. -/
theorem occupation_quadratic_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a d u : Ω → ℝ) (ha : MemLp a 2 μ) (hd : MemLp d 2 μ)
    (lam D : ℝ) (hlam : 0 ≤ lam)
    (hidentity : (∫ y, d y ^ 2 ∂μ) =
      D + (∫ y, a y * d y ∂μ) - 2 * lam * (∫ y, u y ^ 2 ∂μ)) :
    (∫ y, d y ^ 2 ∂μ) ≤ (∫ y, a y ^ 2 ∂μ) + 2 * D := by
  have hcross := integral_cauchy_schwarz μ a d ha hd
  have hkill : 0 ≤ 2 * lam * (∫ y, u y ^ 2 ∂μ) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hlam)
      (integral_nonneg (fun y ↦ sq_nonneg (u y)))
  apply quadratic_bound (integral_nonneg (fun y ↦ sq_nonneg (d y)))
    (integral_nonneg (fun y ↦ sq_nonneg (a y)))
  linarith

theorem occupation_squared_residual_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a d u : Ω → ℝ) (ha : MemLp a 2 μ) (hd : MemLp d 2 μ)
    (lam D : ℝ)
    (hidentity : (∫ y, d y ^ 2 ∂μ) =
      D + (∫ y, a y * d y ∂μ) - 2 * lam * (∫ y, u y ^ 2 ∂μ)) :
    (∫ y, (a y - d y) ^ 2 ∂μ) + (∫ y, d y ^ 2 ∂μ) =
      (∫ y, a y ^ 2 ∂μ) + 2 * (D - 2 * lam * (∫ y, u y ^ 2 ∂μ)) := by
  have hs := integral_square_difference_identity μ a d ha hd
  linarith

theorem occupation_squared_residual_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a d u : Ω → ℝ) (ha : MemLp a 2 μ) (hd : MemLp d 2 μ)
    (lam D : ℝ) (hlam : 0 ≤ lam)
    (hidentity : (∫ y, d y ^ 2 ∂μ) =
      D + (∫ y, a y * d y ∂μ) - 2 * lam * (∫ y, u y ^ 2 ∂μ)) :
    (∫ y, (a y - d y) ^ 2 ∂μ) ≤ (∫ y, a y ^ 2 ∂μ) + 2 * D := by
  have hs := occupation_squared_residual_identity μ a d u ha hd lam D hidentity
  have hd0 := integral_nonneg (μ := μ) (fun y ↦ sq_nonneg (d y))
  have hu0 := integral_nonneg (μ := μ) (fun y ↦ sq_nonneg (u y))
  have hkill : 0 ≤ 2 * lam * (∫ y, u y ^ 2 ∂μ) :=
    mul_nonneg (mul_nonneg (by norm_num) hlam) hu0
  linarith

/-- The fixed-start occupation estimate for an actual Markov kernel.
The occupation measure `ν` is arbitrary: in particular it can be the average
of the first `n` laws of a chain started from a fixed state. All outer
integrability hypotheses are stated explicitly. No local-energy identity is
assumed; it is derived from the resolvent and divergence equations. -/
theorem occupation_kernel_squared_residual_bound {E : Type*} [MeasurableSpace E]
    (P : ProbabilityTheory.Kernel E E) [ProbabilityTheory.IsMarkovKernel P]
    (ν : Measure E) (u h : E → ℝ) (a : E → E → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL2 : ∀ᵐ x ∂ν, MemLp u 2 (P x) ∧ MemLp (a x) 2 (P x))
    (hdiv : ∀ᵐ x ∂ν, (∫ y, a x y ∂P x) = -h x)
    (hres : ∀ᵐ x ∂ν, u x - (∫ y, u y ∂P x) = h x - lam * u x)
    (hia : Integrable (fun x ↦ ∫ y, a x y ^ 2 ∂P x) ν)
    (hip : Integrable (fun x ↦ ∫ y, u y ^ 2 ∂P x) ν)
    (hiu : Integrable (fun x ↦ u x ^ 2) ν)
    (hib : Integrable (fun x ↦ ∫ y, (u x + u y) * a x y ∂P x) ν)
    (hir : Integrable (fun x ↦ ∫ y, (a x y - (u y - u x)) ^ 2 ∂P x) ν) :
    (∫ x, ∫ y, (a x y - (u y - u x)) ^ 2 ∂P x ∂ν) ≤
      (∫ x, ∫ y, a x y ^ 2 ∂P x ∂ν) + 2 *
        ((∫ x, ∫ y, u y ^ 2 ∂P x ∂ν) - (∫ x, u x ^ 2 ∂ν) -
          (∫ x, ∫ y, (u x + u y) * a x y ∂P x ∂ν)) := by
  have hpoint : ∀ᵐ x ∂ν,
      (∫ y, (a x y - (u y - u x)) ^ 2 ∂P x) ≤
        (∫ y, a x y ^ 2 ∂P x) + 2 *
          ((∫ y, u y ^ 2 ∂P x) - u x ^ 2 -
            (∫ y, (u x + u y) * a x y ∂P x)) := by
    filter_upwards [hL2, hdiv, hres] with x hxL2 hxdiv hxres
    have hs := one_step_squared_residual_identity (P x) u (a x) (u x) (h x) lam
      hxL2.1 hxL2.2 hxdiv hxres
    have hd0 := integral_nonneg (μ := P x) (fun y ↦ sq_nonneg (u y - u x))
    have hkill : 0 ≤ 2 * lam * u x ^ 2 := by positivity
    linarith
  have hint := integral_mono_ae hir
    (hia.add (((hip.sub hiu).sub hib).const_mul 2)) hpoint
  calc
    (∫ x, ∫ y, (a x y - (u y - u x)) ^ 2 ∂P x ∂ν) ≤
      ∫ x, (∫ y, a x y ^ 2 ∂P x) + 2 *
        ((∫ y, u y ^ 2 ∂P x) - u x ^ 2 -
          (∫ y, (u x + u y) * a x y ∂P x)) ∂ν := hint
    _ = _ := by
      rw [integral_add (f := fun x ↦ ∫ y, a x y ^ 2 ∂P x)
        (g := fun x ↦ 2 * ((∫ y, u y ^ 2 ∂P x) - u x ^ 2 -
          (∫ y, (u x + u y) * a x y ∂P x)))
        hia (((hip.sub hiu).sub hib).const_mul 2), integral_const_mul,
        integral_sub (f := fun x ↦ (∫ y, u y ^ 2 ∂P x) - u x ^ 2)
          (g := fun x ↦ ∫ y, (u x + u y) * a x y ∂P x) (hip.sub hiu) hib,
        integral_sub hip hiu]

end QuenchedKV.Occupation
end PartOccupation

section PartDivergence
open scoped BigOperators
open MeasureTheory

namespace QuenchedKV.Divergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def cesaro (Q : E →ₗ[ℝ] E) (N : ℕ) : E →ₗ[ℝ] E :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Q ^ k

theorem cesaro_apply (Q : E →ₗ[ℝ] E) (N : ℕ) (v : E) :
    cesaro Q N v = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (Q ^ k) v := by
  simp [cesaro, LinearMap.sum_apply]

theorem power_contraction (Q : E →ₗ[ℝ] E)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖) (N : ℕ) (v : E) : ‖(Q ^ N) v‖ ≤ ‖v‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hQ _).trans ih

theorem cesaro_contraction (Q : E →ₗ[ℝ] E)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖) (N : ℕ) (hN : 0 < N) (v : E) :
    ‖cesaro Q N v‖ ≤ ‖v‖ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [cesaro_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_of_lt hNr))]
  calc
    (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (Q ^ k) v‖ ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖(Q ^ k) v‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hNr))
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, ‖v‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hNr))
      exact Finset.sum_le_sum (fun k _ ↦ power_contraction Q hQ k v)
    _ = ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

theorem cesaro_symmetric (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) (N : ℕ) :
    (cesaro Q N).IsSymmetric := by
  unfold cesaro
  exact (LinearMap.isSymmetric_sum _ (fun k _ ↦ hQ.pow k)).smul (by simp)

theorem cesaro_defect (Q : E →ₗ[ℝ] E) (N : ℕ) (v : E) :
    cesaro Q N v - Q (cesaro Q N v) =
      (N : ℝ)⁻¹ • (v - (Q ^ N) v) := by
  rw [cesaro_apply, map_smul, ← smul_sub]
  congr 1
  have hg := congrArg (fun T : E →ₗ[ℝ] E ↦ T v) (mul_neg_geom_sum Q N)
  simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.sum_apply] using hg

omit [InnerProductSpace ℝ F] in
/-- Energy smoothing for the genuine Cesàro polynomial of a contraction.
The energy identity identifies the abstract gradient with `I-Q`. -/
theorem cesaro_gradient_bound (Q : E →ₗ[ℝ] E)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖) (G : E → F)
    (hG : ∀ v, ‖G v‖ ^ 2 = 2 * inner ℝ v (v - Q v))
    (N : ℕ) (hN : 0 < N) (v : E) :
    (N : ℝ) * ‖G (cesaro Q N v)‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hid : (N : ℝ) * ‖G (cesaro Q N v)‖ ^ 2 =
      2 * inner ℝ (cesaro Q N v) (v - (Q ^ N) v) := by
    rw [hG, cesaro_defect, real_inner_smul_right]
    field_simp
  have hdiff : ‖v - (Q ^ N) v‖ ≤ 2 * ‖v‖ := by
    have hp := power_contraction Q hQ N v
    have ht := norm_sub_le v ((Q ^ N) v)
    linarith
  calc
    (N : ℝ) * ‖G (cesaro Q N v)‖ ^ 2 =
      2 * inner ℝ (cesaro Q N v) (v - (Q ^ N) v) := hid
    _ ≤ 2 * (‖cesaro Q N v‖ * ‖v - (Q ^ N) v‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
    _ ≤ 2 * (‖v‖ * (2 * ‖v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (cesaro_contraction Q hQ N hN v) hdiff
        (norm_nonneg _) (norm_nonneg _)
    _ = 4 * ‖v‖ ^ 2 := by ring

/-- Spectral-free fixed-start divergence smoothing.  The self-adjoint Cesàro
operator, its contraction estimate and its defect are all derived from `Q`.
The divergence hypothesis is the integration-by-parts identity. -/
theorem cesaro_divergence_bound (Q : E →ₗ[ℝ] E)
    (hQnorm : ∀ v, ‖Q v‖ ≤ ‖v‖) (hQsym : Q.IsSymmetric)
    (G : E → F) (hG : ∀ v, ‖G v‖ ^ 2 = 2 * inner ℝ v (v - Q v))
    (b : F) (f : E) (hdiv : ∀ v, inner ℝ f v = -(1 / 2 : ℝ) * inner ℝ b (G v))
    (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * ‖cesaro Q N f‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  let z := cesaro Q N f
  have hzdual : ‖z‖ ^ 2 = -(1 / 2 : ℝ) * inner ℝ b (G (cesaro Q N z)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact ((cesaro_symmetric Q hQsym N) f z).trans (hdiv (cesaro Q N z))
  have hcs := abs_real_inner_le_norm b (G (cesaro Q N z))
  have hneg := neg_le_abs (inner ℝ b (G (cesaro Q N z)))
  have hdual : 2 * ‖z‖ ^ 2 ≤ ‖b‖ * ‖G (cesaro Q N z)‖ := by
    linarith
  have hsq : (2 * ‖z‖ ^ 2) ^ 2 ≤ (‖b‖ * ‖G (cesaro Q N z)‖) ^ 2 := by
    nlinarith [sq_nonneg (‖b‖ * ‖G (cesaro Q N z)‖ - 2 * ‖z‖ ^ 2),
      mul_nonneg (norm_nonneg b) (norm_nonneg (G (cesaro Q N z)))]
  have hgrad := cesaro_gradient_bound Q hQnorm G hG N hN z
  have h₁ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (N : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hgrad (sq_nonneg ‖b‖)
  by_cases hz : z = 0
  · simpa only [show cesaro Q N f = 0 from hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero] using sq_nonneg ‖b‖
  · have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hprod : ((N : ℝ) * ‖z‖ ^ 2 - ‖b‖ ^ 2) * ‖z‖ ^ 2 ≤ 0 := by
      nlinarith [h₁, h₂]
    change (N : ℝ) * ‖z‖ ^ 2 ≤ ‖b‖ ^ 2
    by_contra! hbad
    have hstrict := mul_pos (sub_pos.mpr hbad) hzpos
    linarith

/-- The same estimate stated for a self-adjoint bounded operator on a real
Hilbert space, with contraction expressed using its operator norm. -/
theorem selfAdjoint_cesaro_divergence_bound [CompleteSpace E]
    (Q : E →L[ℝ] E) (hQnorm : ‖Q‖ ≤ 1) (hQsym : IsSelfAdjoint Q)
    (G : E → F) (hG : ∀ v, ‖G v‖ ^ 2 = 2 * inner ℝ v (v - Q v))
    (b : F) (f : E) (hdiv : ∀ v, inner ℝ f v = -(1 / 2 : ℝ) * inner ℝ b (G v))
    (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * ‖cesaro Q.toLinearMap N f‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  apply cesaro_divergence_bound Q.toLinearMap _
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQsym) G hG b f hdiv N hN
  intro v
  calc
    ‖Q v‖ ≤ ‖Q‖ * ‖v‖ := Q.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hQnorm (norm_nonneg v)
    _ = ‖v‖ := one_mul _

section EdgeIntegral

variable {S : Type*} [MeasurableSpace S]

/-- Reversibility and antisymmetry imply the concrete edge integration-by-parts
identity.  For a stationary Markov chain, `Γ` is its one-step edge measure and
`hflip` is detailed balance. This statement uses genuine Bochner integrals. -/
theorem reversible_edge_divergence_identity (Γ : Measure (S × S))
    (hflip : MeasurePreserving Prod.swap Γ Γ) (b : S × S → ℝ) (v : S → ℝ)
    (hanti : ∀ᵐ e ∂Γ, b e.swap = -b e)
    (hleft : Integrable (fun e ↦ b e * v e.1) Γ)
    (hright : Integrable (fun e ↦ b e * v e.2) Γ) :
    (∫ e, b e * v e.1 ∂Γ) =
      -(1 / 2 : ℝ) * (∫ e, b e * (v e.2 - v e.1) ∂Γ) := by
  have hchange := hflip.integral_comp
    (MeasurableEquiv.prodComm.measurableEmbedding) (fun e ↦ b e * v e.1)
  have hswap : (∫ e, b e.swap * v e.2 ∂Γ) = -(∫ e, b e * v e.2 ∂Γ) := by
    calc
      (∫ e, b e.swap * v e.2 ∂Γ) = ∫ e, -(b e * v e.2) ∂Γ := by
        apply integral_congr_ae
        filter_upwards [hanti] with e he
        rw [he]
        ring
      _ = -(∫ e, b e * v e.2 ∂Γ) := integral_neg _
  have heq : (fun e ↦ b e * (v e.2 - v e.1)) =
      (fun e ↦ b e * v e.2 - b e * v e.1) := by
    funext e
    ring
  rw [heq, integral_sub hright hleft]
  change (∫ e, b e.swap * v e.2 ∂Γ) = (∫ e, b e * v e.1 ∂Γ) at hchange
  linarith

end EdgeIntegral

end QuenchedKV.Divergence
end PartDivergence

section PartOccupationLimit
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace ProbabilityTheory

namespace QuenchedKV.OccupationLimit

variable {E : Type*} [MeasurableSpace E]

private theorem ae_zero_of_summable_integral (π : Measure E) (W : ℕ → E → ℝ)
    (hw : ∀ j, Integrable (W j) π) (hpos : ∀ j x, 0 ≤ W j x)
    (hsum : Summable (fun j ↦ ∫ x, W j x ∂π)) :
    ∀ᵐ x ∂π, Tendsto (fun j ↦ W j x) atTop (𝓝 0) := by
  have hnorm (j : ℕ) : eLpNorm (W j) 1 π = ENNReal.ofReal (∫ x, W j x ∂π) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hw j).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hw j)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos j _)]
  have he : (∑' j, eLpNorm (W j) 1 π) ≠ ∞ := by
    simpa only [hnorm] using hsum.tsum_ofReal_lt_top.ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by rfl : (1 : ℝ≥0∞) ≤ 1) he]
    with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _ x)] using hx.tendsto_atTop_zero

/-- The actual finite occupation measure of the chain from the state `x`. -/
noncomputable def occupation (K : Kernel E E) (N : ℕ) (x : E) : Measure E :=
  (N : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range N, (K ^ k) x

theorem occupation_integral (K : Kernel E E) (N : ℕ) (x : E) (f : E → ℝ)
    (hf : ∀ k ∈ Finset.range N, Integrable f ((K ^ k) x)) :
    (∫ y, f y ∂occupation K N x) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ y, f y ∂(K ^ k) x := by
  rw [occupation, integral_smul_measure, integral_finsetSum_measure hf]
  simp

theorem power_invariant (K : Kernel E E) [IsMarkovKernel K] (π : Measure E)
    (hπ : K ∘ₘ π = π) (n : ℕ) : (K ^ n) ∘ₘ π = π := by
  induction n with
  | zero => exact Measure.id_comp
  | succ n ih =>
    rw [pow_succ']
    change (K ∘ₖ (K ^ n)) ∘ₘ π = π
    rw [← Measure.comp_assoc, ih, hπ]

theorem invariant_integrable_rows (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) (hπ : K ∘ₘ π = π) (f : E → ℝ) (hf : Integrable f π)
    (n : ℕ) : ∀ᵐ x ∂π, Integrable f ((K ^ n) x) := by
  apply Measure.ae_integrable_of_integrable_comp
  rw [power_invariant K π hπ n]
  exact hf

theorem invariant_integral_rows (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) (hπ : K ∘ₘ π = π) (f : E → ℝ) (hf : Integrable f π)
    (n : ℕ) :
    Integrable (fun x ↦ ∫ y, f y ∂(K ^ n) x) π ∧
      (∫ x, ∫ y, f y ∂(K ^ n) x ∂π) = ∫ y, f y ∂π := by
  have hi : Integrable f (((K ^ n) ∘ₖ Kernel.const Unit π) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, power_invariant K π hπ n]
    exact hf
  refine ⟨by simpa using hi.integral_comp, ?_⟩
  have he := Kernel.integral_comp hi
  simpa only [Kernel.const_apply, ← Measure.comp_eq_comp_const_apply,
    power_invariant K π hπ n] using he.symm

theorem ae_occupation_of_ae (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) (hπ : K ∘ₘ π = π) {p : E → Prop} (hp : ∀ᵐ y ∂π, p y)
    (N : ℕ) : ∀ᵐ x ∂π, ∀ᵐ y ∂occupation K N x, p y := by
  have hn (n : ℕ) : ∀ᵐ x ∂π, ∀ᵐ y ∂(K ^ n) x, p y := by
    apply Measure.ae_ae_of_ae_comp
    rwa [power_invariant K π hπ n]
  filter_upwards [ae_all_iff.mpr hn] with x hx
  apply Measure.ae_smul_measure
  exact ae_finsetSum_measure_iff.mpr (fun n _ ↦ hx n)

theorem ae_integrable_occupation (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) (hπ : K ∘ₘ π = π) (f : E → ℝ) (hf : Integrable f π)
    (N : ℕ) (hN : 0 < N) : ∀ᵐ x ∂π, Integrable f (occupation K N x) := by
  filter_upwards [ae_all_iff.mpr (invariant_integrable_rows K π hπ f hf)] with x hx
  apply Integrable.smul_measure (integrable_finsetSum_measure.mpr (fun n _ ↦ hx n))
  simp only [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
  omega

/-- The endpoint error vanishes almost everywhere solely from stationary
invariance and summability of the resolvent L² masses. -/
theorem ae_endpoint_error_tendsto_zero (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) (hπ : K ∘ₘ π = π) (N : ℕ → ℕ) (rate : ℕ → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (u : ℕ → E → ℝ)
    (hu : ∀ j, Integrable (fun x ↦ u j x ^ 2) π)
    (hsum : Summable (fun j ↦ rate j * ∫ x, u j x ^ 2 ∂π)) :
    ∀ᵐ x ∂π, Tendsto (fun j ↦ rate j * ∫ y, u j y ^ 2 ∂(K ^ N j) x)
      atTop (𝓝 0) := by
  apply ae_zero_of_summable_integral
  · intro j
    exact (invariant_integral_rows K π hπ (fun x ↦ u j x ^ 2) (hu j) (N j)).1.const_mul _
  · intro j x
    exact mul_nonneg (hrate j) (integral_nonneg (fun y ↦ sq_nonneg (u j y)))
  · simpa only [integral_const_mul,
      (invariant_integral_rows K π hπ (fun x ↦ u _ x ^ 2) (hu _) _).2] using hsum

theorem markov_power_ae (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (n : ℕ) (u : KernelOperator.StateL2 π) :
    (((KernelOperator.markov K π hπ).toLinearMap ^ n) u : E → ℝ) =ᵐ[π]
      fun x ↦ ∫ y, u y ∂(K ^ n) x := by
  induction n generalizing u with
  | zero =>
    filter_upwards with x
    change u x = ∫ y, u y ∂Kernel.id x
    rw [Kernel.id_apply]
    exact (integral_dirac' (u : E → ℝ) x (Lp.stronglyMeasurable u)).symm
  | succ n ih =>
    have hrow : ∀ᵐ x ∂π, ∀ᵐ y ∂(K ^ n) x,
        KernelOperator.markov K π hπ u y = ∫ z, u z ∂K y := by
      apply Measure.ae_ae_of_ae_comp
      rw [power_invariant K π hπ n]
      exact KernelOperator.markov_ae K π hπ u
    have hint := invariant_integrable_rows K π hπ (u : E → ℝ)
      ((Lp.memLp u).integrable (by norm_num)) (n+1)
    filter_upwards [ih (KernelOperator.markov K π hπ u), hrow, hint] with x hx hr hi
    rw [pow_succ, mul_apply_eq_comp]
    change (((KernelOperator.markov K π hπ).toLinearMap ^ n)
      (KernelOperator.markov K π hπ u) : E → ℝ) x = _
    rw [hx]
    calc
      (∫ y, KernelOperator.markov K π hπ u y ∂(K ^ n) x) =
        ∫ y, ∫ z, u z ∂K y ∂(K ^ n) x := integral_congr_ae hr
      _ = ∫ y, u y ∂(K ^ (n+1)) x := by
        rw [pow_succ'] at hi ⊢
        exact (Kernel.integral_comp hi).symm

theorem cesaro_occupation_ae (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (N : ℕ) (u : KernelOperator.StateL2 π) :
    (Divergence.cesaro (KernelOperator.markov K π hπ).toLinearMap N u : E → ℝ) =ᵐ[π]
      fun x ↦ ∫ y, u y ∂occupation K N x := by
  let q := (KernelOperator.markov K π hπ).toLinearMap
  have hpow := ae_all_iff.mpr (fun n ↦ markov_power_ae K π hπ n u)
  have hrows := ae_all_iff.mpr (invariant_integrable_rows K π hπ (u : E → ℝ)
    ((Lp.memLp u).integrable (by norm_num)))
  have hsum := Lp.coeFn_fun_finsetSum (Finset.range N) (fun k ↦ (q ^ k) u)
  have hsmul := Lp.coeFn_smul (N : ℝ)⁻¹ (∑ k ∈ Finset.range N, (q ^ k) u)
  filter_upwards [hpow, hrows, hsum, hsmul] with x hp hr hs hm
  rw [Divergence.cesaro_apply]
  rw [hm, occupation_integral K N x (u : E → ℝ) (fun k _ ↦ hr k)]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl (fun k _ ↦ hp k)

private theorem norm_sq_eq_integral_sq {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The Hilbert smoothing estimate identified with actual fixed-start
occupation integrals of the edge divergence. -/
theorem occupation_divergence_square_bound (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K) (b : KernelOperator.EdgeL2 K π)
    (hb : ∀ᵐ z ∂π ⊗ₘ K, b (Prod.swap z) = -b z) (N : ℕ) (hN : 0 < N) :
    Integrable (fun x ↦ (∫ y, ∫ z, b (y,z) ∂K y ∂occupation K N x) ^ 2) π ∧
      (N : ℝ) * (∫ x, (∫ y, ∫ z, b (y,z) ∂K y ∂occupation K N x) ^ 2 ∂π)
        ≤ ‖b‖ ^ 2 := by
  let q := (KernelOperator.markov K π hπ).toLinearMap
  let f := KernelOperator.conditionalRow K π b
  let r := Divergence.cesaro q N f
  have hr : (r : E → ℝ) =ᵐ[π]
      fun x ↦ ∫ y, ∫ z, b (y,z) ∂K y ∂occupation K N x := by
    have hrow := ae_occupation_of_ae K π hπ (KernelOperator.conditionalRow_ae K π b) N
    filter_upwards [cesaro_occupation_ae K π hπ N f, hrow] with x hx hy
    exact hx.trans (integral_congr_ae hy)
  have hrsq : (fun x ↦ r x ^ 2) =ᵐ[π]
      fun x ↦ (∫ y, ∫ z, b (y,z) ∂K y ∂occupation K N x) ^ 2 :=
    hr.fun_comp (fun t : ℝ ↦ t ^ 2)
  refine ⟨(Lp.memLp r).integrable_sq.congr hrsq, ?_⟩
  rw [← integral_congr_ae hrsq, ← norm_sq_eq_integral_sq π r]
  apply Divergence.cesaro_divergence_bound q (KernelOperator.contraction K π hπ)
    (KernelOperator.symmetric K π hπ hs) (KernelOperator.grad K π hπ)
    (KernelOperator.gradient_energy K π hπ) b f _ N hN
  intro v
  have hd := KernelOperator.divergence_gradient K π hπ hs b hb v
  simp only [inner_neg_left] at hd
  change inner ℝ (KernelOperator.conditionalRow K π b) v = _
  linarith

theorem ae_occupation_divergence_tendsto_zero (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (b : ℕ → KernelOperator.EdgeL2 K π)
    (hb : ∀ j, ∀ᵐ z ∂π ⊗ₘ K, b j (Prod.swap z) = -b j z)
    (hsum : Summable (fun j ↦ (N j : ℝ)⁻¹ * ‖b j‖ ^ 2)) :
    ∀ᵐ x ∂π, Tendsto (fun j ↦ ∫ y, ∫ z, b j (y,z) ∂K y ∂occupation K (N j) x)
      atTop (𝓝 0) := by
  let W := fun j x ↦ (∫ y, ∫ z, b j (y,z) ∂K y ∂occupation K (N j) x) ^ 2
  have hbound (j : ℕ) := occupation_divergence_square_bound K π hπ hs (b j) (hb j) (N j) (hN j)
  have hsumW : Summable (fun j ↦ ∫ x, W j x ∂π) := by
    apply Summable.of_nonneg_of_le (fun j ↦ integral_nonneg (fun x ↦ sq_nonneg _)) _ hsum
    intro j
    have hNr : 0 < (N j : ℝ) := by exact_mod_cast hN j
    rw [← div_eq_inv_mul, le_div_iff₀ hNr]
    simpa only [mul_comm] using (hbound j).2
  have hlim := ae_zero_of_summable_integral π W (fun j ↦ (hbound j).1)
    (fun j x ↦ sq_nonneg _) hsumW
  filter_upwards [hlim] with x hx
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hx
  simpa only [W, Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hh

theorem occupation_telescoping_ae (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) (hπ : K ∘ₘ π = π) (f : E → ℝ)
    (hf : Integrable f π) (hm : StronglyMeasurable f) (N : ℕ) :
    ∀ᵐ x ∂π,
      (∫ y, ∫ z, f z ∂K y ∂occupation K N x) - (∫ y, f y ∂occupation K N x) =
        (N : ℝ)⁻¹ * ((∫ y, f y ∂(K ^ N) x) - f x) := by
  have hKf : Integrable (fun y ↦ ∫ z, f z ∂K y) π := by
    simpa only [pow_one] using (invariant_integral_rows K π hπ f hf 1).1
  have hrowf := ae_all_iff.mpr (invariant_integrable_rows K π hπ f hf)
  have hrowK := ae_all_iff.mpr (invariant_integrable_rows K π hπ _ hKf)
  filter_upwards [hrowf, hrowK] with x hxf hxK
  rw [occupation_integral K N x _ (fun k _ ↦ hxK k),
    occupation_integral K N x _ (fun k _ ↦ hxf k), ← mul_sub,
    ← Finset.sum_sub_distrib]
  have hcomp (k : ℕ) : (∫ y, ∫ z, f z ∂K y ∂(K ^ k) x) =
      ∫ y, f y ∂(K ^ (k+1)) x := by
    have hi := hxf (k+1)
    rw [pow_succ'] at hi ⊢
    exact (Kernel.integral_comp hi).symm
  simp_rw [hcomp]
  rw [Finset.sum_range_sub (fun k ↦ ∫ y, f y ∂(K ^ k) x) N]
  congr 2
  change (∫ y, f y ∂Kernel.id x) = f x
  rw [Kernel.id_apply]
  exact integral_dirac' f x hm

theorem edge_square_rows_integrable (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (a : KernelOperator.EdgeL2 K π) :
    Integrable (fun x ↦ ∫ y, a (x,y) ^ 2 ∂K x) π := by
  have hh := (Measure.integrable_compProd_iff (Lp.memLp a).integrable_sq.1).mp
    (Lp.memLp a).integrable_sq
  simpa only [Real.norm_eq_abs, abs_sq] using hh.2

theorem edge_memLp_rows (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (a : KernelOperator.EdgeL2 K π) :
    ∀ᵐ x ∂π, MemLp (fun y ↦ a (x,y)) 2 (K x) := by
  have hh := (Measure.integrable_compProd_iff (Lp.memLp a).integrable_sq.1).mp
    (Lp.memLp a).integrable_sq
  filter_upwards [hh.1] with x hx
  apply (memLp_two_iff_integrable_sq _).mpr hx
  exact ((Lp.stronglyMeasurable a).comp_measurable measurable_prodMk_left).aestronglyMeasurable

/-- The weighted local-energy hypothesis yields the required norm bound for
`b(x,y)=(u(x)+u(y))*a(x,y)`, using actual edge integrals and reversibility. -/
theorem weighted_edge_norm_bound (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π]
    (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (a b : KernelOperator.EdgeL2 K π) (u : KernelOperator.StateL2 π)
    (w : E → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (ha : ∀ᵐ z ∂π ⊗ₘ K, a z.swap = -a z)
    (hb : ∀ᵐ z ∂π ⊗ₘ K, b z = (u z.1 + u z.2) * a z)
    (he : ∀ᵐ x ∂π, (∫ y, a (x,y) ^ 2 ∂K x) ≤ B * w x)
    (hwu : Integrable (fun x ↦ w x * u x ^ 2) π) :
    ‖b‖ ^ 2 ≤ 4 * B * ∫ x, w x * u x ^ 2 ∂π := by
  let g₁ : E × E → ℝ := fun z ↦ u z.1 ^ 2 * a z ^ 2
  let g₂ : E × E → ℝ := fun z ↦ u z.2 ^ 2 * a z ^ 2
  have hrowa := edge_memLp_rows K π a
  have hlocal : Integrable (fun x ↦ u x ^ 2 * ∫ y, a (x,y) ^ 2 ∂K x) π := by
    apply (hwu.const_mul B).mono'
    · exact ((Lp.stronglyMeasurable u).pow 2).aestronglyMeasurable.mul
        (edge_square_rows_integrable K π a).aestronglyMeasurable
    · filter_upwards [he] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg (fun y ↦ sq_nonneg _)))]
      have hh := mul_le_mul_of_nonneg_left hx (sq_nonneg (u x))
      nlinarith [hh]
  have hg₁ : Integrable g₁ (π ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff _).mpr
    · constructor
      · filter_upwards [hrowa] with x hx
        exact hx.integrable_sq.const_mul (u x ^ 2)
      · simpa only [g₁, Real.norm_eq_abs, abs_mul, abs_sq, integral_const_mul] using hlocal
    · exact ((((Lp.stronglyMeasurable u).comp_measurable measurable_fst).pow 2).mul
        ((Lp.stronglyMeasurable a).pow 2)).aestronglyMeasurable
  have hflip : MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) := ⟨measurable_swap, hs⟩
  have heq : (g₁ ∘ Prod.swap) =ᵐ[π ⊗ₘ K] g₂ := by
    filter_upwards [ha] with z hz
    simp only [g₁, g₂, Function.comp_def, Prod.fst_swap, hz, neg_sq]
  have hg₂ : Integrable g₂ (π ⊗ₘ K) :=
    (hflip.integrable_comp_of_integrable hg₁).congr heq
  have hflipint : (∫ z, g₂ z ∂π ⊗ₘ K) = ∫ z, g₁ z ∂π ⊗ₘ K := by
    rw [← integral_congr_ae heq]
    exact hflip.integral_comp MeasurableEquiv.prodComm.measurableEmbedding g₁
  have hgint : (∫ z, g₁ z ∂π ⊗ₘ K) ≤ B * ∫ x, w x * u x ^ 2 ∂π := by
    rw [Measure.integral_compProd hg₁]
    simp only [g₁, integral_const_mul]
    rw [← integral_const_mul]
    apply integral_mono_ae hlocal (hwu.const_mul B)
    filter_upwards [he] with x hx
    have hh := mul_le_mul_of_nonneg_left hx (sq_nonneg (u x))
    nlinarith [hh]
  rw [norm_sq_eq_integral_sq (π ⊗ₘ K) b]
  have hsq : (∫ z, b z ^ 2 ∂π ⊗ₘ K) ≤ ∫ z, 2 * (g₁ z + g₂ z) ∂π ⊗ₘ K := by
    apply integral_mono_ae (Lp.memLp b).integrable_sq ((hg₁.add hg₂).const_mul 2)
    filter_upwards [hb] with z hz
    rw [hz]
    dsimp [g₁, g₂]
    have hh := mul_nonneg (sq_nonneg (u z.1 - u z.2)) (sq_nonneg (a z))
    nlinarith [hh]
  rw [integral_const_mul, integral_add hg₁ hg₂, hflipint] at hsq
  linarith

/-- The one-step square identity also applies to a state-dependent killing
rate. Its contribution is discarded only after its nonnegativity is proved. -/
theorem occupation_variable_resolvent_bound (K : Kernel E E) [IsMarkovKernel K]
    (ν : Measure E) (u h ell : E → ℝ) (a : E → E → ℝ)
    (hell : ∀ᵐ x ∂ν, 0 ≤ ell x)
    (hL2 : ∀ᵐ x ∂ν, MemLp u 2 (K x) ∧ MemLp (a x) 2 (K x))
    (hdiv : ∀ᵐ x ∂ν, (∫ y, a x y ∂K x) = -h x)
    (hres : ∀ᵐ x ∂ν, u x - (∫ y, u y ∂K x) = h x - ell x * u x)
    (hia : Integrable (fun x ↦ ∫ y, a x y ^ 2 ∂K x) ν)
    (hip : Integrable (fun x ↦ ∫ y, u y ^ 2 ∂K x) ν)
    (hiu : Integrable (fun x ↦ u x ^ 2) ν)
    (hib : Integrable (fun x ↦ ∫ y, (u x + u y) * a x y ∂K x) ν)
    (hir : Integrable (fun x ↦ ∫ y, (a x y - (u y - u x)) ^ 2 ∂K x) ν) :
    (∫ x, ∫ y, (a x y - (u y - u x)) ^ 2 ∂K x ∂ν) ≤
      (∫ x, ∫ y, a x y ^ 2 ∂K x ∂ν) + 2 *
        ((∫ x, ∫ y, u y ^ 2 ∂K x ∂ν) - (∫ x, u x ^ 2 ∂ν) -
          (∫ x, ∫ y, (u x + u y) * a x y ∂K x ∂ν)) := by
  have hpoint : ∀ᵐ x ∂ν,
      (∫ y, (a x y - (u y - u x)) ^ 2 ∂K x) ≤
        (∫ y, a x y ^ 2 ∂K x) + 2 *
          ((∫ y, u y ^ 2 ∂K x) - u x ^ 2 -
            (∫ y, (u x + u y) * a x y ∂K x)) := by
    filter_upwards [hL2, hdiv, hres, hell] with x hxL2 hxdiv hxres hxell
    have hs := Occupation.one_step_squared_residual_identity (K x) u (a x)
      (u x) (h x) (ell x) hxL2.1 hxL2.2 hxdiv hxres
    have hd0 := integral_nonneg (μ := K x) (fun y ↦ sq_nonneg (u y - u x))
    have hkill : 0 ≤ 2 * ell x * u x ^ 2 := by positivity
    linarith
  have hint := integral_mono_ae hir
    (hia.add (((hip.sub hiu).sub hib).const_mul 2)) hpoint
  calc
    (∫ x, ∫ y, (a x y - (u y - u x)) ^ 2 ∂K x ∂ν) ≤
      ∫ x, (∫ y, a x y ^ 2 ∂K x) + 2 *
        ((∫ y, u y ^ 2 ∂K x) - u x ^ 2 -
          (∫ y, (u x + u y) * a x y ∂K x)) ∂ν := hint
    _ = _ := by
      rw [integral_add (f := fun x ↦ ∫ y, a x y ^ 2 ∂K x)
        (g := fun x ↦ 2 * ((∫ y, u y ^ 2 ∂K x) - u x ^ 2 -
          (∫ y, (u x + u y) * a x y ∂K x)))
        hia (((hip.sub hiu).sub hib).const_mul 2), integral_const_mul,
        integral_sub (f := fun x ↦ (∫ y, u y ^ 2 ∂K x) - u x ^ 2)
          (g := fun x ↦ ∫ y, (u x + u y) * a x y ∂K x) (hip.sub hiu) hib,
        integral_sub hip hiu]

theorem residual_square_rows_integrable (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (a : KernelOperator.EdgeL2 K π) (u : KernelOperator.StateL2 π) :
    Integrable (fun x ↦ ∫ y, (a (x,y) - (u y - u x)) ^ 2 ∂K x) π := by
  let r := a - KernelOperator.grad K π hπ u
  have hr : (r : E × E → ℝ) =ᵐ[π ⊗ₘ K] fun z ↦ a z - (u z.2 - u z.1) :=
    (Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.rfl.sub (KernelOperator.gradient_ae K π hπ u))
  apply (edge_square_rows_integrable K π r).congr
  filter_upwards [Measure.ae_ae_of_ae_compProd hr] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

theorem weighted_row_integrable (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π]
    (a b : KernelOperator.EdgeL2 K π) (u : KernelOperator.StateL2 π)
    (hb : ∀ᵐ z ∂π ⊗ₘ K, b z = (u z.1 + u z.2) * a z) :
    Integrable (fun x ↦ ∫ y, (u x + u y) * a (x,y) ∂K x) π := by
  apply ((Lp.memLp (KernelOperator.conditionalRow K π b)).integrable (by norm_num)).congr
  filter_upwards [KernelOperator.conditionalRow_ae K π b,
    Measure.ae_ae_of_ae_compProd hb] with x hx hy
  exact hx.trans (integral_congr_ae hy)

/-- A fixed horizon bound with the genuine endpoint and divergence errors.
The local equations and all required occupation integrability are transported
from π to the finite occupation measure, using stationarity. -/
theorem fixed_occupation_residual_bound (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (a b : KernelOperator.EdgeL2 K π) (u : KernelOperator.StateL2 π)
    (h ell : E → ℝ) (hell : ∀ᵐ x ∂π, 0 ≤ ell x)
    (hb : ∀ᵐ z ∂π ⊗ₘ K, b z = (u z.1 + u z.2) * a z)
    (hdiv : ∀ᵐ x ∂π, (∫ y, a (x,y) ∂K x) = -h x)
    (hres : ∀ᵐ x ∂π, u x - (∫ y, u y ∂K x) = h x - ell x * u x)
    (N : ℕ) (hN : 0 < N) :
    ∀ᵐ x ∂π,
      (∫ y, ∫ z, (a (y,z) - (u z - u y)) ^ 2 ∂K y ∂occupation K N x) ≤
        (∫ y, ∫ z, a (y,z) ^ 2 ∂K y ∂occupation K N x) + 2 *
          ((N : ℝ)⁻¹ * (∫ y, u y ^ 2 ∂(K ^ N) x) -
            (∫ y, ∫ z, b (y,z) ∂K y ∂occupation K N x)) := by
  have hurows : ∀ᵐ x ∂π, MemLp (u : E → ℝ) 2 (K x) := by
    have hh := invariant_integrable_rows K π hπ (fun y ↦ u y ^ 2) (Lp.memLp u).integrable_sq 1
    filter_upwards [hh] with x hx
    apply (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable u).aestronglyMeasurable).mpr
    simpa only [pow_one] using hx
  have hL2 : ∀ᵐ x ∂π, MemLp (u : E → ℝ) 2 (K x) ∧ MemLp (fun y ↦ a (x,y)) 2 (K x) :=
    hurows.and (edge_memLp_rows K π a)
  have hip : Integrable (fun x ↦ ∫ y, u y ^ 2 ∂K x) π := by
    simpa only [pow_one] using
      (invariant_integral_rows K π hπ (fun y ↦ u y ^ 2) (Lp.memLp u).integrable_sq 1).1
  have hbrow : (fun x ↦ ∫ y, b (x,y) ∂K x) =ᵐ[π]
      fun x ↦ ∫ y, (u x + u y) * a (x,y) ∂K x := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hb] with x hx
    exact integral_congr_ae hx
  filter_upwards [ae_occupation_of_ae K π hπ hell N,
    ae_occupation_of_ae K π hπ hL2 N,
    ae_occupation_of_ae K π hπ hdiv N,
    ae_occupation_of_ae K π hπ hres N,
    ae_integrable_occupation K π hπ _ (edge_square_rows_integrable K π a) N hN,
    ae_integrable_occupation K π hπ _ hip N hN,
    ae_integrable_occupation K π hπ _ (Lp.memLp u).integrable_sq N hN,
    ae_integrable_occupation K π hπ _ (weighted_row_integrable K π a b u hb) N hN,
    ae_integrable_occupation K π hπ _ (residual_square_rows_integrable K π hπ a u) N hN,
    occupation_telescoping_ae K π hπ (fun y ↦ u y ^ 2) (Lp.memLp u).integrable_sq
      ((Lp.stronglyMeasurable u).pow 2) N,
    ae_occupation_of_ae K π hπ hbrow N]
    with x hxell hxL2 hxdiv hxres hxia hxip hxiu hxib hxir hxtel hxbr
  have hh := occupation_variable_resolvent_bound K (occupation K N x) u h ell
    (fun y z ↦ a (y,z)) hxell hxL2 hxdiv hxres hxia hxip hxiu hxib hxir
  rw [hxtel, ← integral_congr_ae hxbr] at hh
  have hnon : 0 ≤ (N : ℝ)⁻¹ * u x ^ 2 := by positivity
  nlinarith [hh]

theorem weighted_edge_antisymmetric (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π]
    (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (a b : KernelOperator.EdgeL2 K π) (u : KernelOperator.StateL2 π)
    (ha : ∀ᵐ z ∂π ⊗ₘ K, a z.swap = -a z)
    (hb : ∀ᵐ z ∂π ⊗ₘ K, b z = (u z.1 + u z.2) * a z) :
    ∀ᵐ z ∂π ⊗ₘ K, b z.swap = -b z := by
  have hflip : MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) := ⟨measurable_swap, hs⟩
  have hbs := hflip.quasiMeasurePreserving.ae hb
  filter_upwards [ha, hb, hbs] with z hza hzb hzs
  rw [hzs, hza, hzb]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- The weighted resolvent budget controls both the endpoint and the averaged
weighted-edge divergence. No pointwise ergodic assumption is needed here. -/
theorem ae_weighted_residual_occupation_excess
    (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (a : KernelOperator.EdgeL2 K π) (ha : ∀ᵐ z ∂π ⊗ₘ K, a z.swap = -a z)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (u : ℕ → KernelOperator.StateL2 π) (b : ℕ → KernelOperator.EdgeL2 K π)
    (hb : ∀ j, ∀ᵐ z ∂π ⊗ₘ K, b j z = (u j z.1 + u j z.2) * a z)
    (w h : E → ℝ) (hw : ∀ᵐ x ∂π, 1 ≤ w x)
    (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ᵐ x ∂π, (∫ y, a (x,y) ^ 2 ∂K x) ≤ B * w x)
    (hwu : ∀ j, Integrable (fun x ↦ w x * u j x ^ 2) π)
    (hsum : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, w x * u j x ^ 2 ∂π))
    (hdiv : ∀ᵐ x ∂π, (∫ y, a (x,y) ∂K x) = -h x)
    (hres : ∀ j, ∀ᵐ x ∂π, u j x - (∫ y, u j y ∂K x) =
      h x - ((N j : ℝ)⁻¹ * w x) * u j x) :
    ∀ᵐ x ∂π, ∀ ε > 0, ∀ᶠ j in atTop,
      (∫ y, ∫ z, (a (y,z) - (u j z - u j y)) ^ 2 ∂K y ∂occupation K (N j) x) ≤
        (∫ y, ∫ z, a (y,z) ^ 2 ∂K y ∂occupation K (N j) x) + ε := by
  have hmass (j : ℕ) : (∫ x, u j x ^ 2 ∂π) ≤ ∫ x, w x * u j x ^ 2 ∂π := by
    apply integral_mono_ae (Lp.memLp (u j)).integrable_sq (hwu j)
    filter_upwards [hw] with x hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (u j x))]
  have hsumu : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, u j x ^ 2 ∂π) := by
    apply Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (integral_nonneg (fun x ↦ sq_nonneg _))) _ hsum
    intro j
    exact mul_le_mul_of_nonneg_left (hmass j) (by positivity)
  have hsumb : Summable (fun j ↦ (N j : ℝ)⁻¹ * ‖b j‖ ^ 2) := by
    apply Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (sq_nonneg _)) _ (hsum.mul_left (4 * B))
    intro j
    have hbound := weighted_edge_norm_bound K π hs a (b j) (u j) w B hB ha (hb j) he (hwu j)
    have hh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (N j : ℝ)⁻¹ by positivity)
    nlinarith [hh]
  have hend := ae_endpoint_error_tendsto_zero K π hπ N (fun j ↦ (N j : ℝ)⁻¹)
    (fun j ↦ by positivity) (fun j x ↦ u j x)
    (fun j ↦ (Lp.memLp (u j)).integrable_sq) hsumu
  have hdivlim := ae_occupation_divergence_tendsto_zero K π hπ hs N hN b
    (fun j ↦ weighted_edge_antisymmetric K π hs a (b j) (u j) ha (hb j)) hsumb
  have hfixed (j : ℕ) := fixed_occupation_residual_bound K π hπ a (b j) (u j) h
    (fun x ↦ (N j : ℝ)⁻¹ * w x)
    (show ∀ᵐ x ∂π, 0 ≤ (N j : ℝ)⁻¹ * w x from by
      filter_upwards [hw] with x hx
      exact mul_nonneg (by positivity) (le_trans zero_le_one hx))
    (hb j) hdiv (hres j) (N j) (hN j)
  filter_upwards [hend, hdivlim, ae_all_iff.mpr hfixed] with x hxend hxdiv hxfix
  have herr : Tendsto (fun j ↦ 2 *
      ((N j : ℝ)⁻¹ * (∫ y, u j y ^ 2 ∂(K ^ N j) x) -
        (∫ y, ∫ z, b j (y,z) ∂K y ∂occupation K (N j) x))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hxend.sub hxdiv))
  intro ε hε
  filter_upwards [(tendsto_order.1 herr).2 ε hε] with j hj
  exact (hxfix j).trans (by linarith)

/-- Convert the genuine occupation integral to the explicit normalized sum
required by the fixed-start martingale terminal-energy bound. -/
theorem occupation_excess_to_normalized_sum
    (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (a : KernelOperator.EdgeL2 K π) (N : ℕ → ℕ)
    (u : ℕ → KernelOperator.StateL2 π)
    (hexcess : ∀ᵐ x ∂π, ∀ ε > 0, ∀ᶠ j in atTop,
      (∫ y, ∫ z, (a (y,z) - (u j z - u j y)) ^ 2 ∂K y ∂occupation K (N j) x) ≤
        (∫ y, ∫ z, a (y,z) ^ 2 ∂K y ∂occupation K (N j) x) + ε) :
    ∀ᵐ x ∂π, ∀ ε > 0, ∀ᶠ j in atTop,
      (N j : ℝ)⁻¹ * (∑ i ∈ Finset.range (N j),
        ∫ y, ∫ z, (a (y,z) - (u j z - u j y)) ^ 2 ∂K y ∂(K ^ i) x) ≤
          (∫ y, ∫ z, a (y,z) ^ 2 ∂K y ∂occupation K (N j) x) + ε := by
  have hint (j : ℕ) := ae_all_iff.mpr (invariant_integrable_rows K π hπ _
    (residual_square_rows_integrable K π hπ a (u j)))
  filter_upwards [hexcess, ae_all_iff.mpr hint] with x hx hi
  intro ε hε
  filter_upwards [hx ε hε] with j hj
  rwa [occupation_integral K (N j) x _ (fun i _ ↦ hi j i)] at hj

/-- Raw-field version: all equations and the conclusion refer to the supplied
pointwise observable, not to the arbitrary representative selected by `Lp`. -/
theorem ae_raw_weighted_residual_occupation_excess
    (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (aRaw : E × E → ℝ) (haRaw : MemLp aRaw 2 (π ⊗ₘ K))
    (ha : ∀ᵐ z ∂π ⊗ₘ K, aRaw z.swap = -aRaw z)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (u : ℕ → KernelOperator.StateL2 π) (b : ℕ → KernelOperator.EdgeL2 K π)
    (hb : ∀ j, ∀ᵐ z ∂π ⊗ₘ K, b j z = (u j z.1 + u j z.2) * aRaw z)
    (w : E → ℝ) (hw : ∀ᵐ x ∂π, 1 ≤ w x) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ᵐ x ∂π, (∫ y, aRaw (x,y) ^ 2 ∂K x) ≤ B * w x)
    (hwu : ∀ j, Integrable (fun x ↦ w x * u j x ^ 2) π)
    (hsum : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, w x * u j x ^ 2 ∂π))
    (hres : ∀ j, ∀ᵐ x ∂π, u j x - (∫ y, u j y ∂K x) =
      -(∫ y, aRaw (x,y) ∂K x) - ((N j : ℝ)⁻¹ * w x) * u j x) :
    ∀ᵐ x ∂π, ∀ ε > 0, ∀ᶠ j in atTop,
      (∫ y, ∫ z, (aRaw (y,z) - (u j z - u j y)) ^ 2 ∂K y ∂occupation K (N j) x) ≤
        (∫ y, ∫ z, aRaw (y,z) ^ 2 ∂K y ∂occupation K (N j) x) + ε := by
  let a : KernelOperator.EdgeL2 K π := haRaw.toLp aRaw
  have hae : (a : E × E → ℝ) =ᵐ[π ⊗ₘ K] aRaw := haRaw.coeFn_toLp
  have hflip : MeasurePreserving Prod.swap (π ⊗ₘ K) (π ⊗ₘ K) := ⟨measurable_swap, hs⟩
  have haanti : ∀ᵐ z ∂π ⊗ₘ K, a z.swap = -a z := by
    filter_upwards [hae, hflip.quasiMeasurePreserving.ae hae, ha] with z hz hzs hza
    rw [hzs, hza, hz]
  have hb' (j : ℕ) : ∀ᵐ z ∂π ⊗ₘ K, b j z = (u j z.1 + u j z.2) * a z := by
    filter_upwards [hb j, hae] with z hzb hza
    rw [hza, hzb]
  have hrows := Measure.ae_ae_of_ae_compProd hae
  have hbase : (fun x ↦ ∫ y, a (x,y) ^ 2 ∂K x) =ᵐ[π]
      fun x ↦ ∫ y, aRaw (x,y) ^ 2 ∂K x := by
    filter_upwards [hrows] with x hx
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rw [hy]
  have hdiv : ∀ᵐ x ∂π, (∫ y, a (x,y) ∂K x) = -(-(∫ y, aRaw (x,y) ∂K x)) := by
    filter_upwards [hrows] with x hx
    simpa only [neg_neg] using integral_congr_ae hx
  have he' : ∀ᵐ x ∂π, (∫ y, a (x,y) ^ 2 ∂K x) ≤ B * w x := by
    filter_upwards [he, hbase] with x hx heq
    rwa [heq]
  have hresidual (j : ℕ) :
      (fun x ↦ ∫ y, (a (x,y) - (u j y - u j x)) ^ 2 ∂K x) =ᵐ[π]
        fun x ↦ ∫ y, (aRaw (x,y) - (u j y - u j x)) ^ 2 ∂K x := by
    filter_upwards [hrows] with x hx
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rw [hy]
  have hmain := ae_weighted_residual_occupation_excess K π hπ hs a haanti N hN u b hb'
    w (fun x ↦ -(∫ y, aRaw (x,y) ∂K x)) hw B hB he' hwu hsum hdiv hres
  have hobase (j : ℕ) := ae_occupation_of_ae K π hπ hbase (N j)
  have hores (j : ℕ) := ae_occupation_of_ae K π hπ (hresidual j) (N j)
  filter_upwards [hmain, ae_all_iff.mpr hobase, ae_all_iff.mpr hores] with x hx hxbase hxres
  intro ε hε
  filter_upwards [hx ε hε] with j hj
  rwa [integral_congr_ae (hxres j), integral_congr_ae (hxbase j)] at hj

theorem raw_residual_square_rows_integrable (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (aRaw : E × E → ℝ) (haRaw : MemLp aRaw 2 (π ⊗ₘ K))
    (u : KernelOperator.StateL2 π) :
    Integrable (fun x ↦ ∫ y, (aRaw (x,y) - (u y - u x)) ^ 2 ∂K x) π := by
  let a : KernelOperator.EdgeL2 K π := haRaw.toLp aRaw
  have hae : (a : E × E → ℝ) =ᵐ[π ⊗ₘ K] aRaw := haRaw.coeFn_toLp
  apply (residual_square_rows_integrable K π hπ a u).congr
  filter_upwards [Measure.ae_ae_of_ae_compProd hae] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

theorem raw_occupation_excess_to_normalized_sum
    (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : K ∘ₘ π = π)
    (aRaw : E × E → ℝ) (haRaw : MemLp aRaw 2 (π ⊗ₘ K))
    (N : ℕ → ℕ) (u : ℕ → KernelOperator.StateL2 π)
    (hexcess : ∀ᵐ x ∂π, ∀ ε > 0, ∀ᶠ j in atTop,
      (∫ y, ∫ z, (aRaw (y,z) - (u j z - u j y)) ^ 2 ∂K y ∂occupation K (N j) x) ≤
        (∫ y, ∫ z, aRaw (y,z) ^ 2 ∂K y ∂occupation K (N j) x) + ε) :
    ∀ᵐ x ∂π, ∀ ε > 0, ∀ᶠ j in atTop,
      (N j : ℝ)⁻¹ * (∑ i ∈ Finset.range (N j),
        ∫ y, ∫ z, (aRaw (y,z) - (u j z - u j y)) ^ 2 ∂K y ∂(K ^ i) x) ≤
          (∫ y, ∫ z, aRaw (y,z) ^ 2 ∂K y ∂occupation K (N j) x) + ε := by
  have hint (j : ℕ) := ae_all_iff.mpr (invariant_integrable_rows K π hπ _
    (raw_residual_square_rows_integrable K π hπ aRaw haRaw (u j)))
  filter_upwards [hexcess, ae_all_iff.mpr hint] with x hx hi
  intro ε hε
  filter_upwards [hx ε hε] with j hj
  rwa [occupation_integral K (N j) x _ (fun i _ ↦ hi j i)] at hj

end QuenchedKV.OccupationLimit
end PartOccupationLimit

section PartMartingaleApprox
namespace QuenchedKV.Approximation

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

/-- The resolvent decomposition at every deterministic path and horizon.
The transition expectation may depend on its position in the path. -/
theorem resolvent_decomposition (u q h : ℕ → ℝ) (lam : ℝ)
    (hres : ∀ i, u i - q i = h i - lam * u i) (k : ℕ) :
    (∑ i ∈ Finset.range k, h i) -
      (∑ i ∈ Finset.range k, (u (i+1) - q i)) =
    u 0 - u k + lam * ∑ i ∈ Finset.range k, u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    linarith [hres k]

/-- The telescoping identity with a state-dependent resolvent drift. -/
theorem drift_decomposition (u q h d : ℕ → ℝ)
    (hres : ∀ i, u i - q i = h i - d i) (k : ℕ) :
    (∑ i ∈ Finset.range k, h i) -
      (∑ i ∈ Finset.range k, (u (i+1) - q i)) =
    u 0 - u k + ∑ i ∈ Finset.range k, d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    linarith [hres k]

/-- Centering each increment by its conditional expectation in the actual filtration. -/
noncomputable def centeredSum {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (Z (i+1) ω - (P[Z (i+1) | F i]) ω)

theorem centeredSum_zero {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) (Z : ℕ → Ω → ℝ) :
    centeredSum F P Z 0 = 0 := by
  funext ω
  simp [centeredSum]

theorem centeredSum_succ {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) (Z : ℕ → Ω → ℝ) (n : ℕ) :
    centeredSum F P Z (n+1) = centeredSum F P Z n + (Z (n+1) - P[Z (n+1) | F n]) := by
  funext ω
  exact Finset.sum_range_succ _ _

/-- This definition indeed produces an integrable martingale for integrable
adapted observations under a finite measure, even when the observation at each
time has a different law. -/
theorem martingale_centeredSum {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ)
    (hadapt : StronglyAdapted F Z) (hint : ∀ i, Integrable (Z i) P) :
    Martingale (centeredSum F P Z) F P := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    induction n with
    | zero => rw [centeredSum_zero]; exact stronglyMeasurable_const
    | succ n ih =>
      rw [centeredSum_succ]
      exact (ih.mono (F.mono (Nat.le_succ n))).add
        ((hadapt (n+1)).sub ((stronglyMeasurable_condExp (μ := P) (f := Z (n+1))
          (m := F n)).mono (F.mono (Nat.le_succ n))))
  · intro n
    induction n with
    | zero => rw [centeredSum_zero]; exact integrable_zero Ω ℝ P
    | succ n ih =>
      rw [centeredSum_succ]
      exact ih.add ((hint (n+1)).sub integrable_condExp)
  · intro n
    have heq : centeredSum F P Z (n+1) - centeredSum F P Z n =
        Z (n+1) - P[Z (n+1) | F n] := by
      rw [centeredSum_succ, add_sub_cancel_left]
    rw [heq]
    have he := condExp_sub (hint (n+1)) (integrable_condExp (μ := P)
      (m := F n) (f := Z (n+1))) (F n)
    rw [condExp_of_stronglyMeasurable (F.le n) stronglyMeasurable_condExp
      integrable_condExp] at he
    simpa using he

/-- Summability of the expected nonnegative errors implies their almost sure
convergence to zero. -/
theorem ae_tendsto_zero_of_summable_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℕ → Ω → ℝ) (hw : ∀ j, Integrable (W j) P)
    (hpos : ∀ j ω, 0 ≤ W j ω) (hsum : Summable (fun j ↦ ∫ ω, W j ω ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun j ↦ W j ω) atTop (𝓝 0) := by
  have hnorm (j : ℕ) : eLpNorm (W j) 1 P = ENNReal.ofReal (∫ ω, W j ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hw j).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hw j)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos j _)]
  have he : (∑' j, eLpNorm (W j) 1 P) ≠ ∞ := by
    simpa only [hnorm] using hsum.tsum_ofReal_lt_top.ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by rfl : (1 : ℝ≥0∞) ≤ 1) he] with ω hω
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _ ω)] using hω.tendsto_atTop_zero

/-- Pathwise Cauchy--Schwarz on every prefix, with the same upper bound
independently of the endpoint k. -/
theorem prefix_drift_sq_le (z : ℕ → ℝ) {k N : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (lam : ℝ) :
    (lam * (∑ i ∈ Finset.range k, z i) / Real.sqrt N)^2 ≤
    lam^2 * ∑ i ∈ Finset.range N, (z i)^2 := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ)) z
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at h₁
  have h₂ : (∑ i ∈ Finset.range k, (z i)^2) ≤ ∑ i ∈ Finset.range N, (z i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ ↦ sq_nonneg _)
  have h₃ : (∑ i ∈ Finset.range k, z i)^2 ≤ (N : ℝ) * ∑ i ∈ Finset.range N, (z i)^2 :=
    h₁.trans (mul_le_mul (by exact_mod_cast hk) h₂
      (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)) (by positivity))
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by exact_mod_cast hN), mul_pow]
  calc
    lam ^ 2 * (∑ i ∈ Finset.range k, z i) ^ 2 ≤
      lam ^ 2 * ((N : ℝ) * ∑ i ∈ Finset.range N, (z i) ^ 2) :=
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
    _ = _ := by ring

/-- Under the stationary marginal law, the square budget for the cumulative
row j drift has mean lambda_j times the L² mass of that row. This proves the
uniform-in-time almost sure negligibility of the drift directly from the
spectral summability estimate. -/
theorem ae_uniform_resolvent_drift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (μ : Measure E) (X : ℕ → Ω → E)
    (hX : ∀ i, MeasurePreserving (X i) P μ) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (u : ℕ → E → ℝ) (hu : ∀ j, MemLp (u j) 2 μ)
    (hsum : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, (u j x)^2 ∂μ)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(N j : ℝ)⁻¹ * (∑ i ∈ Finset.range k, u j (X i ω)) / Real.sqrt (N j)| < ε := by
  let W : ℕ → Ω → ℝ := fun j ω ↦ ((N j : ℝ)⁻¹)^2 *
    ∑ i ∈ Finset.range (N j), (u j (X i ω))^2
  have hu2 j := (hu j).integrable_sq
  have hcomp (j i : ℕ) : Integrable (fun ω ↦ (u j (X i ω))^2) P :=
    ((hX i).integrable_comp (hu2 j).1).2 (hu2 j)
  have hWint (j : ℕ) : Integrable (W j) P := by
    apply Integrable.const_mul
    exact integrable_finsetSum _ (fun i _ ↦ hcomp j i)
  have hmean (j i : ℕ) : (∫ ω, (u j (X i ω))^2 ∂P) = ∫ x, (u j x)^2 ∂μ := by
    rw [← (hX i).map_eq]
    exact (integral_map (hX i).measurable.aemeasurable
      ((hX i).map_eq ▸ (hu2 j).1)).symm
  have hbudget (j : ℕ) : (∫ ω, W j ω ∂P) = (N j : ℝ)⁻¹ * ∫ x, (u j x)^2 ∂μ := by
    dsimp only [W]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hcomp j i)]
    simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp : (N j : ℝ) ≠ 0 := by exact_mod_cast (hN j).ne'
    field_simp
  have hlim := ae_tendsto_zero_of_summable_integral P W hWint
    (fun j ω ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)))
    (by simpa only [hbudget] using hsum)
  filter_upwards [hlim] with ω hω ε hε
  filter_upwards [(tendsto_order.1 hω).2 (ε ^ 2) (sq_pos_of_pos hε)] with j hj k hk
  have hb := prefix_drift_sq_le (fun i ↦ u j (X i ω)) (hN j) hk (N j : ℝ)⁻¹
  change ((N j : ℝ)⁻¹)^2 * (∑ i ∈ Finset.range (N j), (u j (X i ω))^2) < _ at hj
  exact (sq_lt_sq).1 (by simpa only [abs_of_pos hε] using hb.trans_lt hj) |>.trans_le
    (le_of_eq (abs_of_pos hε))


/-- At a genuine Ionescu--Tulcea trajectory issued from a point, the
one-step conditional expectation coincides with the integral of the same
observable against the physical transition kernel. Each row of the kernel
may depend on the entire preceding history. -/
theorem condExp_next_traj {E : Type*} [MeasurableSpace E]
    (κ : (n : ℕ) → Kernel (↥(Finset.Iic n) → E) E) [∀ n, IsMarkovKernel (κ n)]
    (x₀ : ↥(Finset.Iic (0:ℕ)) → E) (u : E → ℝ) (humeas : Measurable u)
    (n : ℕ) (hint : Integrable (fun ω : ℕ → E ↦ u (ω (n+1))) (Kernel.traj κ 0 x₀)) :
    (Kernel.traj κ 0 x₀)[fun ω : ℕ → E ↦ u (ω (n+1)) | Filtration.piLE n]
      =ᵐ[Kernel.traj κ 0 x₀] fun ω ↦ ∫ y, u y ∂κ n (Preorder.frestrictLe n ω) := by
  have he := Kernel.condExp_traj (X := fun _ ↦ E) (κ := κ) (a := 0) (b := n)
    (Nat.zero_le n) hint
  refine he.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  let z := Preorder.frestrictLe n ω
  have hp : (Kernel.traj κ n z).map (fun w : ℕ → E ↦ w (n+1)) = κ n z := by
    rw [← Kernel.map_apply _ (measurable_pi_apply _) _,
      Kernel.map_traj_succ_self]
  change (∫ p : ℕ → E, u (p (n+1)) ∂Kernel.traj κ n z) = ∫ y, u y ∂κ n z
  rw [← hp, integral_map (measurable_pi_apply _).aemeasurable
    humeas.stronglyMeasurable.aestronglyMeasurable]

private lemma three_errors {x y z ε : ℝ} (hε : 0 < ε)
    (hx : |x| < ε/4) (hy : |y| < ε/4) (hz : |z| < ε/4) : |x-y+z| < ε := by
  calc
    |x-y+z| ≤ |x-y|+|z| := abs_add_le _ _
    _ ≤ |x|+|y|+|z| := add_le_add
      (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)) (le_refl |z|)
    _ < ε := by linarith

/-- Full triangular martingale approximation with a state-dependent drift in
the stationary path law. The uniform boundary and cumulative drift estimates
are explicit hypotheses. The one-step conditional-expectation identity is
supplied by `condExp_next_traj` in the canonical fixed-start realization. -/
theorem triangular_martingale_approximation_with_drift {Ω E : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Measure E) [IsFiniteMeasure μ] (F : Filtration ℕ m)
    (X : ℕ → Ω → E) (hX : ∀ i, MeasurePreserving (X i) P μ)
    (Q : Kernel E E) [IsMarkovKernel Q]
    (N : ℕ → ℕ) (u d : ℕ → E → ℝ) (h : E → ℝ)
    (hu : ∀ j, MemLp (u j) 2 μ)
    (had : ∀ j, StronglyAdapted F (fun i ω ↦ u j (X i ω)))
    (hQ : ∀ j i, P[fun ω ↦ u j (X (i+1) ω) | F i] =ᵐ[P]
      fun ω ↦ ∫ y, u j y ∂Q (X i ω))
    (hres : ∀ j, ∀ᵐ x ∂μ, u j x - (∫ y, u j y ∂Q x) =
      h x - d j x)
    (hdrift : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(∑ i ∈ Finset.range k, d j (X i ω)) / Real.sqrt (N j)| < ε)
    (hbound : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |u j (X k ω) / Real.sqrt (N j)| < ε) :
    (∀ j, Martingale (centeredSum F P (fun i ω ↦ u j (X i ω))) F P) ∧
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |((∑ i ∈ Finset.range k, h (X i ω)) -
        centeredSum F P (fun i ω ↦ u j (X i ω)) k ω) / Real.sqrt (N j)| < ε := by
  constructor
  · intro j
    apply martingale_centeredSum _ _ _ (had _)
    intro i
    have hi : Integrable (u j) μ := (hu j).integrable (by norm_num)
    exact ((hX i).integrable_comp hi.1).2 hi
  have hall : ∀ᵐ ω ∂P, ∀ j i,
      u j (X i ω) - P[fun η ↦ u j (X (i+1) η) | F i] ω =
        h (X i ω) - d j (X i ω) := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [(hX i).quasiMeasurePreserving.ae (hres j), hQ j i] with ω hr hc
    rw [hc]
    exact hr
  filter_upwards [hall, hbound, hdrift] with ω hx hb hd ε hε
  have hε4 : 0 < ε / 4 := by linarith
  filter_upwards [hb (ε/4) hε4, hd (ε/4) hε4] with j hjb hjd k hk
  have htel := drift_decomposition (fun i ↦ u j (X i ω))
    (fun i ↦ P[fun η ↦ u j (X (i+1) η) | F i] ω) (fun i ↦ h (X i ω))
    (fun i ↦ d j (X i ω)) (hx j) k
  change |((∑ i ∈ Finset.range k, h (X i ω)) -
    ∑ i ∈ Finset.range k, (u j (X (i+1) ω) -
      P[fun η ↦ u j (X (i+1) η) | F i] ω)) / Real.sqrt (N j)| < ε
  rw [htel, add_div, sub_div]
  exact three_errors hε (hjb 0 (Nat.zero_le _)) (hjb k hk) (hjd k hk)

/-- For the ordinary resolvent the cumulative-drift condition follows from
the spectral series in the stationary marginal measure. -/
theorem triangular_martingale_approximation {Ω E : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Measure E) [IsFiniteMeasure μ] (F : Filtration ℕ m)
    (X : ℕ → Ω → E) (hX : ∀ i, MeasurePreserving (X i) P μ)
    (Q : Kernel E E) [IsMarkovKernel Q]
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (u : ℕ → E → ℝ) (h : E → ℝ)
    (hu : ∀ j, MemLp (u j) 2 μ)
    (had : ∀ j, StronglyAdapted F (fun i ω ↦ u j (X i ω)))
    (hQ : ∀ j i, P[fun ω ↦ u j (X (i+1) ω) | F i] =ᵐ[P]
      fun ω ↦ ∫ y, u j y ∂Q (X i ω))
    (hres : ∀ j, ∀ᵐ x ∂μ, u j x - (∫ y, u j y ∂Q x) =
      h x - (N j : ℝ)⁻¹ * u j x)
    (hsum : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, (u j x)^2 ∂μ))
    (hbound : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |u j (X k ω) / Real.sqrt (N j)| < ε) :
    (∀ j, Martingale (centeredSum F P (fun i ω ↦ u j (X i ω))) F P) ∧
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |((∑ i ∈ Finset.range k, h (X i ω)) -
        centeredSum F P (fun i ω ↦ u j (X i ω)) k ω) / Real.sqrt (N j)| < ε := by
  apply triangular_martingale_approximation_with_drift P μ F X hX Q N u
    (fun j x ↦ (N j : ℝ)⁻¹ * u j x) h hu had hQ hres _ hbound
  simpa only [← Finset.mul_sum] using ae_uniform_resolvent_drift P μ X hX N hN u hu hsum

/-- Each conditionally centered observation has squared expectation bounded
by the uncentered second moment, by integrating conditional variance. -/
theorem centered_increment_secondMoment_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (Z : Ω → ℝ) (hZ : MemLp Z 2 P) :
    (∫ ω, (Z ω - P[Z | m] ω)^2 ∂P) ≤ ∫ ω, (Z ω)^2 ∂P := by
  change (∫ ω, ((Z - P[Z | m]) ^ 2) ω ∂P) ≤ ∫ ω, (Z ^ 2) ω ∂P
  calc
    _ = ∫ ω, (condVar m Z P) ω ∂P := (integral_condExp hm).symm
    _ ≤ ∫ ω, (P[Z ^ 2 | m]) ω ∂P := integral_mono_ae integrable_condVar
      integrable_condExp (condVar_ae_le_condExp_sq hm hZ)
    _ = _ := integral_condExp hm

theorem memLp_centeredSum {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ i, MemLp (Z i) 2 P) (n : ℕ) : MemLp (centeredSum F P Z n) 2 P := by
  induction n with
  | zero => rw [centeredSum_zero]; exact MemLp.zero
  | succ n ih =>
    rw [centeredSum_succ]
    exact ih.add ((hZ (n+1)).sub ((hZ (n+1)).condExp one_le_two))

/-- Terminal isometry and conditional variance bound the second moment of
the actual martingale by the sum of the uncentered second moments. -/
theorem centeredSum_secondMoment_le {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ)
    (hadapt : StronglyAdapted F Z) (hZ : ∀ i, MemLp (Z i) 2 P) (n : ℕ) :
    (∫ ω, (centeredSum F P Z n ω)^2 ∂P) ≤
      ∑ i ∈ Finset.range n, ∫ ω, (Z (i+1) ω)^2 ∂P := by
  have hM := martingale_centeredSum F P Z hadapt (fun i ↦ (hZ i).integrable one_le_two)
  induction n with
  | zero => simp [centeredSum]
  | succ n ih =>
    have hstep := Maximal.martingale_increment_isometry P F (centeredSum F P Z)
      hM (memLp_centeredSum F P Z hZ) n (n+1) n.le_succ
    have hdiff (ω : Ω) : centeredSum F P Z (n+1) ω - centeredSum F P Z n ω =
        Z (n+1) ω - P[Z (n+1) | F n] ω := by
      rw [centeredSum_succ]
      exact add_sub_cancel_left _ _
    simp only [hdiff] at hstep
    rw [Finset.sum_range_succ]
    have hvar := centered_increment_secondMoment_le P (F n) (F.le n) _ (hZ (n+1))
    linarith only [ih, hvar, hstep]

/-- Maximal probability bound under the given initial path law. -/
theorem centeredSum_maximal_prob_le {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ)
    (hadapt : StronglyAdapted F Z) (hZ : ∀ i, MemLp (Z i) 2 P)
    (n : ℕ) (z : ℝ) (hz : 0 < z) :
    P {ω | ∃ k ≤ n, z ≤ |centeredSum F P Z k ω|} ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range n, ∫ ω, (Z (i+1) ω)^2 ∂P) / z^2) := by
  have hM := martingale_centeredSum F P Z hadapt (fun i ↦ (hZ i).integrable one_le_two)
  exact (Maximal.martingale_maximal_prob P F (centeredSum F P Z) hM
    (memLp_centeredSum F P Z hZ) n z hz).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (centeredSum_secondMoment_le F P Z hadapt hZ n) (sq_nonneg z)))

section MarkovEdges

open FixedStartKVTarget

variable {E : Type*} [MeasurableSpace E]

/-- The edge observed at the next time is adapted to the canonical filtration. -/
def edgeObs (b : E × E → ℝ) : ℕ → (ℕ → E) → ℝ
  | 0, _ => 0
  | i+1, ω => b (ω i, ω (i+1))

theorem measurable_coord_piLE {i n : ℕ} (hi : i ≤ n) :
    Measurable[Filtration.piLE n] (fun ω : ℕ → E ↦ ω i) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr hi⟩ : ↥(Finset.Iic n))).comp
    (comap_measurable (Preorder.frestrictLe n))

theorem stronglyAdapted_edgeObs (b : E × E → ℝ) (hb : Measurable b) :
    StronglyAdapted Filtration.piLE (edgeObs b) := by
  intro i
  cases i with
  | zero => exact stronglyMeasurable_const
  | succ i =>
    exact (hb.comp ((measurable_coord_piLE i.le_succ).prodMk
      (measurable_coord_piLE (le_refl (i+1))))).stronglyMeasurable

/-- The uncentered edge sum and its martingale part are functions of the path
and kernel alone. These representatives can be used under every initial law. -/
def edgeSum (a : E × E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range n, a (ω i, ω (i+1))

noncomputable def edgeMart (K : Kernel E E) (b : E × E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range n, (b (ω i, ω (i+1)) - ∫ y, b (ω i,y) ∂K (ω i))

theorem edgeMart_eq_centeredSum
    (K : Kernel E E) [IsMarkovKernel K] (μ : Measure E) [IsProbabilityMeasure μ]
    (b : E × E → ℝ) (hb : Measurable b)
    (hi : ∀ i, Integrable (edgeObs b (i+1)) (pathLaw K μ)) :
    ∀ᵐ ω ∂pathLaw K μ, ∀ n, edgeMart K b n ω =
      centeredSum Filtration.piLE (pathLaw K μ) (edgeObs b) n ω := by
  filter_upwards [ae_all_iff.mpr (fun i ↦ PathKernel.condExp_edge K μ i b hb (hi i))] with ω hω n
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z ↦ b (ω i,ω (i+1)) - z) (hω i).symm

/-- Fixed-start second moment of a single physical edge, expressed through
the kernel iterate in the occupation measure. -/
theorem fixedStart_edge_secondMoment (K : Kernel E E) [IsMarkovKernel K]
    (x : E) (b : E × E → ℝ) (hb : Measurable b) (i : ℕ)
    (hL2 : MemLp (edgeObs b (i+1)) 2 (fixedStartLaw K x)) :
    (∫ ω, (edgeObs b (i+1) ω)^2 ∂fixedStartLaw K x) =
      ∫ y, ∫ z, (b (y,z))^2 ∂K y ∂(K ^ i) x := by
  let T : (ℕ → E) → E × E := fun ω ↦ (ω i, ω (i+1))
  have hT : Measurable T := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hm : (fixedStartLaw K x).map T = (K ^ i) x ⊗ₘ K :=
    (PathKernel.edge_marginal K (Measure.dirac x) i).trans
      (congrArg (fun ν ↦ ν ⊗ₘ K) (PathKernel.coord_pow K x i))
  have hm2 : Measurable (fun yz ↦ (b yz)^2) := hb.pow_const 2
  have hi : Integrable (fun yz ↦ (b yz)^2) ((fixedStartLaw K x).map T) :=
    (integrable_map_measure hm2.stronglyMeasurable.aestronglyMeasurable hT.aemeasurable).mpr
      hL2.integrable_sq
  have : IsMarkovKernel (K ^ i) := PathKernel.isMarkov_pow K i
  calc
    _ = ∫ yz, (b yz)^2 ∂(fixedStartLaw K x).map T :=
      (integral_map hT.aemeasurable hm2.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ yz, (b yz)^2 ∂((K^i) x ⊗ₘ K) := by rw [hm]
    _ = _ := Measure.integral_compProd (hm ▸ hi)

/-- Doob's inequality for the physical edge martingale from a particular
state. Its right hand side is exactly the unnormalized occupation of the
one-step edge energy. -/
theorem fixedStart_edgeMart_maximal
    (K : Kernel E E) [IsMarkovKernel K] (x : E) (b : E × E → ℝ) (hb : Measurable b)
    (hL2 : ∀ i, MemLp (edgeObs b i) 2 (fixedStartLaw K x)) (n : ℕ) (z : ℝ) (hz : 0 < z) :
    (fixedStartLaw K x) {ω | ∃ k ≤ n, z ≤ |edgeMart K b k ω|} ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range n, ∫ y, ∫ v, (b (y,v))^2 ∂K y ∂(K^i) x) / z^2) := by
  have he := edgeMart_eq_centeredSum K (Measure.dirac x) b hb
    (fun i ↦ (hL2 (i+1)).integrable one_le_two)
  have he' : {ω | ∃ k ≤ n, z ≤ |edgeMart K b k ω|} =ᵐ[fixedStartLaw K x]
      {ω | ∃ k ≤ n, z ≤ |centeredSum Filtration.piLE (fixedStartLaw K x) (edgeObs b) k ω|} := by
    filter_upwards [he] with ω hω
    simp only [hω]
    rfl
  rw [measure_congr he']
  apply (centeredSum_maximal_prob_le Filtration.piLE _ (edgeObs b)
    (stronglyAdapted_edgeObs b hb) hL2 n z hz).trans_eq
  simp only [fixedStart_edge_secondMoment K x b hb _ (hL2 (_+1))]

/-- The required square integrability on every finite horizon follows by
disintegration from square integrability against the stationary edge law. -/
theorem ae_fixedStart_memLp_edgeObs (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hinv : K ∘ₘ π = π)
    (b : E × E → ℝ) (hb : Measurable b) (hL2 : MemLp b 2 (π ⊗ₘ K)) :
    ∀ᵐ x ∂π, ∀ i, MemLp (edgeObs b i) 2 (fixedStartLaw K x) := by
  refine ae_all_iff.mpr fun i ↦ ?_
  cases i with
  | zero => exact .of_forall fun _ ↦ MemLp.zero
  | succ i =>
    let T : (ℕ → E) → E × E := fun ω ↦ (ω i,ω (i+1))
    have hT : Measurable T := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hm : (pathLaw K π).map T = π ⊗ₘ K := PathKernel.edge_stationary K π hinv i
    have hL : MemLp (edgeObs b (i+1)) 2 (pathLaw K π) :=
      (memLp_map_measure_iff hb.stronglyMeasurable.aestronglyMeasurable hT.aemeasurable).mp
        (hm.symm ▸ hL2)
    have hdis := ErgodicTheory.trajectory_integrable_disintegration (historyKernel K) π hL.integrable_sq
    filter_upwards [hdis] with x hx
    exact (memLp_two_iff_integrable_sq (hb.comp hT).stronglyMeasurable.aestronglyMeasurable).mpr hx

def residualEdge (a : E × E → ℝ) (u : E → ℝ) (z : E × E) : ℝ :=
  a z - (u z.2 - u z.1)

theorem measurable_residualEdge {a : E × E → ℝ} {u : E → ℝ}
    (ha : Measurable a) (hu : Measurable u) : Measurable (residualEdge a u) :=
  ha.sub ((hu.comp measurable_snd).sub (hu.comp measurable_fst))

theorem residualEdge_mean (K : Kernel E E) [IsMarkovKernel K] (a : E × E → ℝ)
    (u d : E → ℝ) (x : E) (ha : Integrable (fun y ↦ a (x,y)) (K x))
    (hu : Integrable u (K x))
    (hres : u x - (∫ y, u y ∂K x) = -(∫ y, a (x,y) ∂K x) - d x) :
    (∫ y, residualEdge a u (x,y) ∂K x) = -d x := by
  simp only [residualEdge]
  have hdu : Integrable (fun y ↦ u y - u x) (K x) := hu.sub (integrable_const (u x))
  rw [integral_sub ha hdu, integral_sub hu (integrable_const (u x)),
    integral_const, probReal_univ, one_smul]
  linarith only [hres]

theorem residualEdge_memLp (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hinv : K ∘ₘ π = π)
    (a : E × E → ℝ) (u : E → ℝ) (ha : MemLp a 2 (π ⊗ₘ K)) (hu : MemLp u 2 π) :
    MemLp (residualEdge a u) 2 (π ⊗ₘ K) := by
  have hf : MeasurePreserving Prod.fst (π ⊗ₘ K) π := ⟨measurable_fst, Measure.fst_compProd π K⟩
  have hs : MeasurePreserving Prod.snd (π ⊗ₘ K) π :=
    ⟨measurable_snd, (Measure.snd_compProd π K).trans hinv⟩
  exact ha.sub ((hu.comp_measurePreserving hs).sub (hu.comp_measurePreserving hf))

theorem ae_residualEdge_mean (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hinv : K ∘ₘ π = π)
    (a : E × E → ℝ) (u d : E → ℝ) (ha : MemLp a 2 (π ⊗ₘ K)) (hu : MemLp u 2 π)
    (hres : ∀ᵐ x ∂π, u x - (∫ y, u y ∂K x) = -(∫ y, a (x,y) ∂K x) - d x) :
    ∀ᵐ x ∂π, (∫ y, residualEdge a u (x,y) ∂K x) = -d x := by
  have hi := (Measure.integrable_compProd_iff ha.aestronglyMeasurable).mp (ha.integrable one_le_two)
  have hui : Integrable u (K ∘ₘ π) := hinv.symm ▸ hu.integrable one_le_two
  filter_upwards [hi.1, Measure.ae_integrable_of_integrable_comp hui, hres] with x hax hux hx
  exact residualEdge_mean K a u d x hax hux hx

theorem residual_edge_path_identity (K : Kernel E E) (a : E × E → ℝ) (u d : E → ℝ)
    (ω : ℕ → E) (hrow : ∀ i, (∫ y, residualEdge a u (ω i,y) ∂K (ω i)) = -d (ω i)) (k : ℕ) :
    edgeSum a k ω - edgeMart K (residualEdge a u) k ω =
      u (ω k) - u (ω 0) - ∑ i ∈ Finset.range k, d (ω i) := by
  simp only [edgeSum, edgeMart]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, hrow k]
    dsimp only [residualEdge] at *
    linarith only [ih]

/-- The fixed-start martingale and uncentered edge sum differ by a boundary
and the cumulative weighted drift, simultaneously for all times in a row. -/
theorem ae_fixedStart_residual_approximation (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hinv : K ∘ₘ π = π)
    (a : E × E → ℝ) (u d : ℕ → E → ℝ) (N : ℕ → ℕ)
    (hrow : ∀ j, ∀ᵐ x ∂π, (∫ y, residualEdge a (u j) (x,y) ∂K x) = -d j x)
    (hbound : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |u j (ω k) / Real.sqrt (N j)| < ε)
    (hdrift : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(∑ i ∈ Finset.range k, d j (ω i)) / Real.sqrt (N j)| < ε) :
    ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(edgeSum a k ω - edgeMart K (residualEdge a (u j)) k ω) / Real.sqrt (N j)| < ε := by
  have hh : ∀ᵐ ω ∂pathLaw K π, ∀ j i,
      (∫ y, residualEdge a (u j) (ω i,y) ∂K (ω i)) = -d j (ω i) := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ ?_
    have hstat : MeasurePreserving (fun ω : ℕ → E ↦ ω i) (pathLaw K π) π :=
      ⟨measurable_pi_apply _, PathKernel.coord_stationary K π hinv i⟩
    exact hstat.quasiMeasurePreserving.ae (hrow j)
  have hhr := ErgodicTheory.trajectory_disintegration (historyKernel K) π hh
  filter_upwards [hhr, hbound, hdrift] with x hx hy hz
  filter_upwards [hx, hy, hz] with ω hω hb hd ε hε
  have hε4 : 0 < ε/4 := by linarith only [hε]
  filter_upwards [hb (ε/4) hε4, hd (ε/4) hε4] with j hjb hjd k hk
  rw [residual_edge_path_identity K a (u j) (d j) ω (hω j) k, sub_div, sub_div,
    sub_eq_add_neg (_ - _) _]
  exact three_errors hε (hjb k hk) (hjb 0 (Nat.zero_le _)) (by simpa only [abs_neg] using hjd k hk)

theorem measurable_edgeSum (a : E × E → ℝ) (ha : Measurable a) (n : ℕ) :
    Measurable (edgeSum a n) := Finset.measurable_fun_sum _ fun _ _ ↦
  ha.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem stronglyAdapted_edgeSum (d : E × E → ℝ) (hd : Measurable d) :
    StronglyAdapted Filtration.piLE (edgeSum d) := by
  intro n
  induction n with
  | zero =>
    have h : edgeSum d 0 = fun _ ↦ 0 := by funext ω; simp [edgeSum]
    rw [h]
    exact stronglyMeasurable_const
  | succ n ih =>
    have h : edgeSum d (n+1) = edgeSum d n + edgeObs d (n+1) := by
      funext ω
      exact Finset.sum_range_succ _ _
    rw [h]
    exact (ih.mono (Filtration.piLE.mono n.le_succ)).add (stronglyAdapted_edgeObs d hd (n+1))

/-- The raw physical edge increments form an actual square-integrable
martingale from almost every fixed start whenever their conditional mean
vanishes in the stationary measure. -/
theorem ae_fixedStart_martingale_edgeSum
    (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (hπ : K ∘ₘ π = π) (d : E × E → ℝ) (hd : Measurable d) (h2 : MemLp d 2 (π ⊗ₘ K))
    (h0 : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, Martingale (edgeSum d) Filtration.piLE (fixedStartLaw K x) ∧
      ∀ k, MemLp (edgeSum d k) 2 (fixedStartLaw K x) := by
  have hz : ∀ᵐ ω ∂pathLaw K π, ∀ i, (∫ y, d (ω i,y) ∂K (ω i)) = 0 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hm : MeasurePreserving (fun ω : ℕ → E ↦ ω i) (pathLaw K π) π :=
      ⟨measurable_pi_apply _, PathKernel.coord_stationary K π hπ i⟩
    exact hm.quasiMeasurePreserving.ae h0
  have hz' := ErgodicTheory.trajectory_disintegration (historyKernel K) π hz
  filter_upwards [ae_fixedStart_memLp_edgeObs K π hπ d hd h2, hz'] with x hx hrow
  have he := edgeMart_eq_centeredSum K (Measure.dirac x) d hd (fun i ↦ (hx (i+1)).integrable one_le_two)
  have heq (k : ℕ) : centeredSum Filtration.piLE (fixedStartLaw K x) (edgeObs d) k
      =ᵐ[fixedStartLaw K x] edgeSum d k := by
    filter_upwards [he,hrow] with ω hω hr
    refine (hω k).symm.trans ?_
    simp only [edgeMart, edgeSum, hr, sub_zero]
  have hm := martingale_centeredSum Filtration.piLE (fixedStartLaw K x) (edgeObs d)
    (stronglyAdapted_edgeObs d hd) (fun i ↦ (hx i).integrable one_le_two)
  exact ⟨hm.congr (stronglyAdapted_edgeSum d hd) heq,
    fun k ↦ MemLp.ae_eq (heq k) (memLp_centeredSum Filtration.piLE _ _ hx k)⟩

theorem ae_fixedStart_scaled_martingale_edgeSum
    (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (hπ : K ∘ₘ π = π) (d : E × E → ℝ) (hd : Measurable d) (h2 : MemLp d 2 (π ⊗ₘ K))
    (h0 : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) : ∀ᵐ x ∂π, ∀ n : ℕ,
      Martingale (fun k ω ↦ (Real.sqrt n)⁻¹ * edgeSum d k ω) Filtration.piLE (fixedStartLaw K x) ∧
      ∀ k, MemLp (fun ω ↦ (Real.sqrt n)⁻¹ * edgeSum d k ω) 2 (fixedStartLaw K x) := by
  filter_upwards [ae_fixedStart_martingale_edgeSum K π hπ d hd h2 h0] with x hx n
  exact ⟨hx.1.smul (Real.sqrt n)⁻¹, fun k ↦ (hx.2 k).const_mul _⟩

theorem measurable_edgeMart (K : Kernel E E) [IsMarkovKernel K] (a : E × E → ℝ)
    (ha : Measurable a) (n : ℕ) : Measurable (edgeMart K a n) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply (ha.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)))).sub
  exact (ha.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable.comp
    (measurable_pi_apply _)

private lemma tendsto_zero_measure_eventually_absent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (habsent : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) :
    Tendsto (fun n ↦ P (A n)) atTop (𝓝 0) := by
  let f (n : ℕ) := (A n).indicator (fun _ : Ω ↦ (1 : ℝ))
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) P :=
    (measurable_const.indicator (hA n)).stronglyMeasurable.aestronglyMeasurable
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 ((0 : Ω → ℝ) ω)) := by
    filter_upwards [habsent] with ω hw
    exact tendsto_const_nhds.congr' (hw.mono fun n hn ↦ (Set.indicator_of_notMem hn _).symm)
  have hp := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae hmeas hconv)) 1 zero_lt_one
  have he (n : ℕ) : {ω | 1 ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} = A n := by
    ext ω
    by_cases h : ω ∈ A n <;> simp [f, h]
  simpa only [he] using hp

private lemma threshold_split {a m ε s : ℝ} (hs : 0 < s) (ha : ε*s ≤ |a|) :
    ε/2 ≤ |(a-m)/s| ∨ ε/2*s ≤ |m| := by
  by_contra! h
  have hdiff : |a-m| < (ε/2)*s := (div_lt_iff₀ hs).mp
    (by simpa only [abs_div, abs_of_pos hs] using h.1)
  have htri := abs_add_le (a-m) m
  rw [sub_add_cancel] at htri
  linarith only [ha, h.2, hdiff, htri]

private lemma normalized_energy (B ε : ℝ) {n : ℕ} (hn : 0 < n) (hε : 0 < ε) :
    B / (ε/2 * Real.sqrt n)^2 = (4/ε^2) * ((n : ℝ)⁻¹ * B) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hε.ne']
  ring

/-- A residual occupation estimate and the negligible boundary give the
quenched maximal-probability estimate on the actual canonical trajectories.
The arbitrarily small `δ` and the parameter `t` above `C` express a limsup
bound by `4*C/ε²`. -/
theorem ae_fixedStart_edgeSum_occupation_bound
    (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (hinv : K ∘ₘ π = π) (a : E × E → ℝ) (ha : Measurable a)
    (u d : ℕ → E → ℝ) (hu : ∀ j, Measurable (u j)) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (ha2 : MemLp a 2 (π ⊗ₘ K)) (hu2 : ∀ j, MemLp (u j) 2 π)
    (hres : ∀ j, ∀ᵐ x ∂π, u j x - (∫ y, u j y ∂K x) = -(∫ y, a (x,y) ∂K x) - d j x)
    (hbound : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |u j (ω k) / Real.sqrt (N j)| < ε)
    (hdrift : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(∑ i ∈ Finset.range k, d j (ω i)) / Real.sqrt (N j)| < ε) :
    ∀ᵐ x ∂π, ∀ C : ℝ, (∀ t > C, ∀ᶠ j in atTop,
      (N j : ℝ)⁻¹ * (∑ i ∈ Finset.range (N j),
        ∫ y, ∫ z, residualEdge a (u j) (y,z)^2 ∂K y ∂(K^i) x) ≤ t) →
    ∀ ε > 0, ∀ t > C, ∀ δ > 0, ∀ᶠ j in atTop,
      (fixedStartLaw K x) {ω | ∃ k ≤ N j, ε * Real.sqrt (N j) ≤ |edgeSum a k ω|} ≤
        ENNReal.ofReal δ + ENNReal.ofReal ((4/ε^2)*t) := by
  let b (j : ℕ) := residualEdge a (u j)
  have hb (j : ℕ) : Measurable (b j) := measurable_residualEdge ha (hu j)
  have hL2 (j : ℕ) := residualEdge_memLp K π hinv a (u j) ha2 (hu2 j)
  have hrow (j : ℕ) := ae_residualEdge_mean K π hinv a (u j) (d j) ha2 (hu2 j) (hres j)
  have hs := ae_all_iff.mpr (fun j ↦ ae_fixedStart_memLp_edgeObs K π hinv (b j) (hb j) (hL2 j))
  have hcomp := ae_fixedStart_residual_approximation K π hinv a u d N hrow hbound hdrift
  filter_upwards [hs, hcomp] with x hx herror C hocc ε hε t ht δ hδ
  let A (j : ℕ) := {ω | ∃ k ≤ N j, ε/2 ≤ |(edgeSum a k ω - edgeMart K (b j) k ω) / Real.sqrt (N j)|}
  have hm (j : ℕ) : MeasurableSet (A j) := by
    dsimp only [A]
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion (fun k ↦ ?_)
    by_cases hk : k ≤ N j
    · simp only [hk, true_and]
      exact measurableSet_le measurable_const (continuous_abs.measurable.comp
        (((measurable_edgeSum a ha k).sub (measurable_edgeMart K (b j) (hb j) k)).div_const _))
    · simp [hk]
  have hε₂ : 0 < ε/2 := half_pos hε
  have hbad := tendsto_zero_measure_eventually_absent (fixedStartLaw K x) A hm (by
    filter_upwards [herror] with ω hω
    filter_upwards [hω (ε/2) hε₂] with j hj
    exact fun ⟨k,hk,hlarge⟩ ↦ not_le_of_gt (hj k hk) hlarge)
  filter_upwards [(tendsto_order.1 hbad).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ),
    hocc t ht] with j he hbudgetj
  let z := (ε/2)*Real.sqrt (N j)
  let B := {ω | ∃ k ≤ N j, z ≤ |edgeMart K (b j) k ω|}
  have hroot : 0 < Real.sqrt (N j) := Real.sqrt_pos_of_pos (by exact_mod_cast hN j)
  have hsub : {ω | ∃ k ≤ N j, ε*Real.sqrt (N j) ≤ |edgeSum a k ω|} ⊆ A j ∪ B := by
    rintro ω ⟨k,hk,ha'⟩
    rcases threshold_split (m := edgeMart K (b j) k ω) hroot ha' with h | h
    · exact Or.inl ⟨k,hk,h⟩
    · exact Or.inr ⟨k,hk,h⟩
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add he.le ?_))
  apply (fixedStart_edgeMart_maximal K x (b j) (hb j) (hx j) (N j) z
    (mul_pos hε₂ hroot)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [show z = _ from rfl, normalized_energy _ ε (hN j) hε]
  exact mul_le_mul_of_nonneg_left hbudgetj (div_nonneg (by norm_num) (sq_nonneg _))

/-- A complete conditional maximal-probability bound for an antisymmetric
edge current with a weighted resolvent. The constant is quantified at each
starting state and bounds only the ordinary edge energy averaged by the
unperturbed kernel. The moving residual-energy estimate is proved by the
weighted resolvent identity and the divergence estimate. -/
theorem ae_fixedStart_weighted_residual_tail
    (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (hπ : K ∘ₘ π = π) (hs : (π ⊗ₘ K).map Prod.swap = π ⊗ₘ K)
    (a : KernelOperator.EdgeL2 K π) (ha : ∀ᵐ z ∂π ⊗ₘ K, a z.swap = -a z)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (u : ℕ → KernelOperator.StateL2 π)
    (b : ℕ → KernelOperator.EdgeL2 K π)
    (hb : ∀ j, ∀ᵐ z ∂π ⊗ₘ K, b j z = (u j z.1 + u j z.2) * a z)
    (w h : E → ℝ) (hw : ∀ᵐ x ∂π, 1 ≤ w x) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ᵐ x ∂π, (∫ y, a (x,y)^2 ∂K x) ≤ B * w x)
    (hwu : ∀ j, Integrable (fun x ↦ w x * u j x^2) π)
    (hsum : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, w x * u j x^2 ∂π))
    (hdiv : ∀ᵐ x ∂π, (∫ y, a (x,y) ∂K x) = -h x)
    (hres : ∀ j, ∀ᵐ x ∂π, u j x - (∫ y, u j y ∂K x) =
      h x - ((N j : ℝ)⁻¹ * w x) * u j x)
    (hbound : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |u j (ω k) / Real.sqrt (N j)| < ε)
    (hdrift : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw K x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(∑ i ∈ Finset.range k, ((N j : ℝ)⁻¹ * w (ω i)) * u j (ω i)) / Real.sqrt (N j)| < ε) :
    ∀ᵐ x ∂π, ∀ C : ℝ, (∀ t > C, ∀ᶠ j in atTop,
      (∫ y, ∫ z, a (y,z)^2 ∂K y ∂OccupationLimit.occupation K (N j) x) ≤ t) →
    ∀ ε > 0, ∀ t > C, ∀ δ > 0, ∀ᶠ j in atTop,
      (fixedStartLaw K x) {ω | ∃ k ≤ N j, ε * Real.sqrt (N j) ≤ |edgeSum a k ω|} ≤
        ENNReal.ofReal δ + ENNReal.ofReal ((4/ε^2)*t) := by
  let d (j : ℕ) (x : E) := ((N j : ℝ)⁻¹ * w x) * u j x
  have hrow (j : ℕ) : ∀ᵐ x ∂π, u j x - (∫ y, u j y ∂K x) =
      -(∫ y, a (x,y) ∂K x) - d j x := by
    filter_upwards [hdiv, hres j] with x hd hr
    simpa only [d, hd, neg_neg] using hr
  have htail := ae_fixedStart_edgeSum_occupation_bound K π hπ a (Lp.stronglyMeasurable a).measurable
    (fun j ↦ (u j : E → ℝ)) d (fun j ↦ (Lp.stronglyMeasurable (u j)).measurable) N hN
    (Lp.memLp a) (fun j ↦ Lp.memLp (u j)) hrow hbound hdrift
  have hmove := OccupationLimit.occupation_excess_to_normalized_sum K π hπ a N u
    (OccupationLimit.ae_weighted_residual_occupation_excess K π hπ hs a ha N hN u b hb
      w h hw B hB he hwu hsum hdiv hres)
  filter_upwards [htail, hmove] with x hM hmove C hocc
  apply hM C
  intro t ht
  have hmid : C < (t+C)/2 := by linarith only [ht]
  have htol : 0 < (t-C)/2 := by linarith only [ht]
  filter_upwards [hmove ((t-C)/2) htol, hocc ((t+C)/2) hmid] with j hj hk
  exact hj.trans (by linarith only [hk])

end MarkovEdges

end QuenchedKV.Approximation
end PartMartingaleApprox

section PartErgodicMarkov
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology ENNReal BigOperators ProbabilityTheory

namespace QuenchedKV.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]
variable (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]

/-- Every finite-time edge observable integrable in the invariant edge law
has a finite expectation at almost every fixed start. -/
theorem ae_fixedStart_edgeIntegrable (hinv : K ∘ₘ μ = μ) {b : S × S → ℝ}
    (hb : Integrable b (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, ∀ k : ℕ, Integrable (fun ω : ℕ → S ↦ b (ω k,ω (k+1))) (fixedStartLaw K x) := by
  apply ae_all_iff.mpr
  intro k
  have hmp : MeasurePreserving (fun ω : ℕ → S ↦ (ω k,ω (k+1))) (pathLaw K μ) (μ ⊗ₘ K) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _), PathKernel.edge_stationary K μ hinv k⟩
  exact trajectory_integrable_disintegration (historyKernel K) μ (hmp.integrable_comp_of_integrable hb)

/-- The average, up to a horizon n, of the actual conditional expectations
given on each step by the canonical filtration. -/
noncomputable def conditionalEdgeAverage (P : Measure (ℕ → S)) (b : ℕ → S × S → ℝ)
    (n : ℕ) (ω : ℕ → S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    (P[fun ξ : ℕ → S ↦ b n (ξ k,ξ (k+1)) | Filtration.piLE k]) ω

/-- Every one of the conditional expectations in the finite sum is represented
by the transition kernel applied at the current coordinate. -/
theorem ae_conditionalEdgeAverage (b : ℕ → S × S → ℝ)
    (hb : ∀ n, Measurable (b n))
    (hi : ∀ n k, Integrable (fun ω : ℕ → S ↦ b n (ω k,ω (k+1))) (pathLaw K μ)) :
    ∀ᵐ ω ∂pathLaw K μ, ∀ n, conditionalEdgeAverage (pathLaw K μ) b n ω =
      pathAverage (fun z ↦ ∫ y, b n (z,y) ∂K z) n ω := by
  have hce (n k : ℕ) := PathKernel.condExp_edge K μ k (b n) (hb n) (hi n k)
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hce n)] with ω hω
  intro n
  simp only [conditionalEdgeAverage, pathAverage, hω]

/-- Almost sure convergence of the normalized predictable bracket of the
stationary edge increments under almost every fixed-start path law. -/
theorem ae_fixedStart_conditional_bracket
    (hinv : K ∘ₘ μ = μ) (herg : Ergodic shift (pathLaw K μ))
    {d : S × S → ℝ} (hm : Measurable d) (hd : Integrable (fun z ↦ d z ^ 2) (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂fixedStartLaw K x,
      Tendsto (fun n ↦ conditionalEdgeAverage (fixedStartLaw K x) (fun _ z ↦ d z ^ 2) n ω)
        atTop (𝓝 (∫ z, d z ^ 2 ∂(μ ⊗ₘ K))) := by
  filter_upwards [ae_fixedStart_edgeIntegrable K μ hinv hd,
    ae_fixedStart_edgeBracket (historyKernel K) μ herg K hd] with x hx hvar
  have hce := ae_conditionalEdgeAverage K (Measure.dirac x) (fun _ z ↦ d z ^ 2)
    (fun _ ↦ hm.pow_const 2) (fun _ k ↦ hx k)
  filter_upwards [hce,hvar] with ω heq hω
  exact hω.congr' <| Filter.Eventually.of_forall fun n ↦ (heq n).symm

/-- The genuine normalized conditional Lindeberg sum, expressed using
conditional expectation of the truncated edge squares in the fixed-start
canonical filtration. The common full-measure set of starts works for every
diverging cutoff sequence. -/
theorem ae_fixedStart_conditional_lindeberg
    (hinv : K ∘ₘ μ = μ) (herg : Ergodic shift (pathLaw K μ))
    {d : S × S → ℝ} (hm : Measurable d) (hd : Integrable (fun z ↦ d z ^ 2) (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, ∀ (c : ℕ → ℝ), Tendsto c atTop atTop →
      ∀ᵐ ω ∂fixedStartLaw K x, Tendsto
        (fun n ↦ conditionalEdgeAverage (fixedStartLaw K x) (fun k ↦ edgeTail d (c k)) n ω)
        atTop (𝓝 0) := by
  filter_upwards [ae_fixedStart_edgeIntegrable K μ hinv hd,
    ae_fixedStart_edgeLindeberg (historyKernel K) μ herg K hm hd] with x hx hlind
  intro c hc
  have hmeas (r : ℝ) : Measurable (edgeTail d r) :=
    (hm.pow_const 2).ite
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)) measurable_const
  have hi (n k : ℕ) :
      Integrable (fun ω : ℕ → S ↦ edgeTail d (c n) (ω k,ω (k+1))) (fixedStartLaw K x) := by
    apply (hx k).mono' (((hmeas _).comp ((measurable_pi_apply k).prodMk
      (measurable_pi_apply (k+1)))).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro ω
    change ‖edgeTail d (c n) (ω k,ω (k+1))‖ ≤ d (ω k,ω (k+1)) ^ 2
    by_cases h : c n < |d (ω k,ω (k+1))| <;> simp [edgeTail, h, sq_nonneg]
  have hce := ae_conditionalEdgeAverage K (Measure.dirac x) (fun n ↦ edgeTail d (c n))
    (fun n ↦ hmeas _) hi
  filter_upwards [hce,hlind] with ω heq hω
  exact (hω c hc).congr' <| Filter.Eventually.of_forall fun n ↦ (heq n).symm

/-- The occupancy average of the genuine time-marginal measures obtained by
iterating the Markov kernel on the initial distribution. -/
noncomputable def occupationAverage (ν : Measure S) (f : S → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    ∫ y, f y ∂((fun ρ : Measure S ↦ K ∘ₘ ρ)^[k] ν)

/-- Projection of a fixed-start path's expected occupation average to its
iterated kernel marginal measures. -/
theorem expected_pathAverage_eq_occupation (f : S → ℝ) (hm : Measurable f)
    (hi : ∀ k, Integrable (fun ω : ℕ → S ↦ f (ω k)) (pathLaw K μ)) (n : ℕ) :
    (∫ ω, pathAverage f n ω ∂pathLaw K μ) = occupationAverage K μ f n := by
  unfold pathAverage occupationAverage
  rw [integral_const_mul, integral_finsetSum _ (fun k _ ↦ hi k)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← PathKernel.coord_iterate K μ k]
  exact (integral_map (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable).symm

/-- The Cesàro smoothing of an essentially bounded observable tends to its
stationary mean at almost every starting point. -/
theorem ae_fixedStart_occupationAverage (hinv : K ∘ₘ μ = μ)
    (herg : Ergodic shift (pathLaw K μ)) {f : S → ℝ} (hm : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ occupationAverage K (Measure.dirac x) f n)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  have hfi := Integrable.of_bound hm.aestronglyMeasurable C hb
  have hi (k : ℕ) : ∀ᵐ x ∂μ, Integrable (fun ω : ℕ → S ↦ f (ω k)) (fixedStartLaw K x) := by
    have hmp : MeasurePreserving (fun ω : ℕ → S ↦ ω k) (pathLaw K μ) μ :=
      ⟨measurable_pi_apply _, PathKernel.coord_stationary K μ hinv k⟩
    exact trajectory_integrable_disintegration (historyKernel K) μ (hmp.integrable_comp_of_integrable hfi)
  filter_upwards [ae_all_iff.mpr hi,
    ae_fixedStart_expected_average_ae_bound (historyKernel K) μ herg
      hm.aestronglyMeasurable C hC hb] with x hx hlim
  exact hlim.congr' (Filter.Eventually.of_forall (expected_pathAverage_eq_occupation K (Measure.dirac x) f hm hx))

end QuenchedKV.ErgodicTheory
end PartErgodicMarkov

section PartClock
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace QuenchedKV.Clock

variable {E : Type*} [MeasurableSpace E]

private theorem weight_ne_zero (d : ℝ≥0) : 1+d ≠ 0 := by positivity

/-- At state `x`, the chain attempts a `P`-step with probability
`1/(1 + e x)` and otherwise stays put. -/
noncomputable def slowed (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e) : Kernel E E where
  toFun x := (↑((1 + e x)⁻¹) : ℝ≥0∞) • P x +
    (↑(e x * (1 + e x)⁻¹) : ℝ≥0∞) • Measure.dirac x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((by fun_prop : Measurable (fun x ↦ (↑((1 + e x)⁻¹) : ℝ≥0∞))).mul
      (P.measurable_coe hs)).add
      ((by fun_prop : Measurable (fun x ↦ (↑(e x * (1 + e x)⁻¹) : ℝ≥0∞))).mul
        (show Measurable (fun x : E ↦ Measure.dirac x s) from Kernel.id.measurable_coe hs))

theorem slowed_apply (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e) (x : E) :
    slowed P e he x = (↑((1 + e x)⁻¹) : ℝ≥0∞) • P x +
      (↑(e x * (1 + e x)⁻¹) : ℝ≥0∞) • Measure.dirac x := rfl

instance slowed_isMarkovKernel (P : Kernel E E) [IsMarkovKernel P]
    (e : E → ℝ≥0) (he : Measurable e) : IsMarkovKernel (slowed P e he) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hc : (1 + e x)⁻¹ + e x * (1 + e x)⁻¹ = 1 := by
    calc
      _ = (1 + e x) * (1 + e x)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ (weight_ne_zero _)
  simp only [slowed_apply, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.coe_add, hc, ENNReal.coe_one]

/-- The unnormalised invariant measure multiplies the original stationary
measure by the expected holding time `1+e`. -/
noncomputable def weighted (π : Measure E) (e : E → ℝ≥0) : Measure E :=
  π.withDensity fun x ↦ (↑(1 + e x) : ℝ≥0∞)

/-- The weighted slowed edge law adds exactly a measure on the diagonal. -/
theorem weighted_edge_law (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [SigmaFinite π] (e : E → ℝ≥0) (he : Measurable e) :
    (weighted π e) ⊗ₘ (slowed P e he) =
      π ⊗ₘ P + (π.withDensity fun x ↦ (e x : ℝ≥0∞)).map Function.diag := by
  change (π.withDensity fun x ↦ (↑(1+e x) : ℝ≥0∞)) ⊗ₘ _ = _
  rw [← Measure.compProd_id (μ := π.withDensity (fun x ↦ (e x : ℝ≥0∞)))]
  ext s hs
  rw [Measure.compProd_apply hs, add_apply, Measure.compProd_apply hs,
    Measure.compProd_apply hs,
    lintegral_withDensity_eq_lintegral_mul π (by fun_prop) (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_withDensity_eq_lintegral_mul π (by fun_prop) (Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_add_left (Kernel.measurable_kernel_prodMk_left hs)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, slowed_apply, add_apply, smul_apply, smul_eq_mul,
    Kernel.id_apply]
  rw [mul_add, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (weight_ne_zero _),
    ENNReal.coe_one, one_mul, ← mul_assoc, ← ENNReal.coe_mul]
  have hw : (1 + e x) * (e x * (1 + e x)⁻¹) = e x := by
    rw [mul_left_comm, mul_inv_cancel₀ (weight_ne_zero _), mul_one]
  rw [hw]


theorem weighted_mass (π : Measure E) [IsProbabilityMeasure π] (e : E → ℝ≥0) :
    weighted π e univ = 1 + ∫⁻ x, (e x : ℝ≥0∞) ∂π := by
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [ENNReal.coe_add, ENNReal.coe_one]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]

/-- Normalisation of the stationary law of the chain with holding. -/
noncomputable def clockLaw (π : Measure E) (e : E → ℝ≥0) : Measure E :=
  (weighted π e univ)⁻¹ • weighted π e

theorem clockLaw_probability (π : Measure E) [IsProbabilityMeasure π]
    (e : E → ℝ≥0) (hint : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞) :
    IsProbabilityMeasure (clockLaw π e) := by
  refine ⟨?_⟩
  simp only [clockLaw, smul_apply, smul_eq_mul, weighted_mass]
  apply ENNReal.inv_mul_cancel
  · simp
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hint⟩

theorem clockLaw_ae_iff (π : Measure E) [IsProbabilityMeasure π]
    (e : E → ℝ≥0) (he : Measurable e) (hint : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    (p : E → Prop) : (∀ᵐ x ∂clockLaw π e, p x) ↔ ∀ᵐ x ∂π, p x := by
  have hZ : (weighted π e univ)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero, weighted_mass]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hint⟩
  have ha : (∀ᵐ x ∂clockLaw π e, p x) ↔ ∀ᵐ x ∂weighted π e, p x := by
    simp only [ae_iff, clockLaw, smul_apply, smul_eq_mul, mul_eq_zero, hZ, false_or]
  rw [ha, weighted, ae_withDensity_iff (by fun_prop)]
  simp

/-- Reversibility expressed by symmetry of the stationary edge probability. -/
theorem slowed_edge_symmetry (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π]
    (hrev : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P) (e : E → ℝ≥0) (he : Measurable e) :
    ((clockLaw π e) ⊗ₘ (slowed P e he)).map Prod.swap =
      (clockLaw π e) ⊗ₘ (slowed P e he) := by
  have : SigmaFinite (weighted π e) := by unfold weighted; infer_instance
  rw [clockLaw, Measure.compProd_smul_left, weighted_edge_law,
    Measure.map_smul _ measurable_swap.aemeasurable, Measure.map_add _ _ measurable_swap,
    hrev, Measure.map_map measurable_swap (show Measurable (Function.diag : E → E × E) from measurable_id.prodMk measurable_id)]
  rfl

theorem slowed_invariant (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π]
    (hrev : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P) (e : E → ℝ≥0) (he : Measurable e)
    (hint : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞) :
    (slowed P e he).Invariant (clockLaw π e) := by
  have := clockLaw_probability π e hint
  have h := congrArg Measure.fst (slowed_edge_symmetry P π hrev e he)
  rw [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] at h
  exact h

/-- Every nonnegative observable which vanishes on holding edges has its
stationary edge integral rescaled by the same fixed normalizer. -/
theorem normalized_edge_integral (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (e : E → ℝ≥0) (he : Measurable e)
    (F : E × E → ℝ≥0∞) (hF : Measurable F) (hzero : ∀ x, F (x,x) = 0) :
    (∫⁻ z, F z ∂(clockLaw π e ⊗ₘ slowed P e he)) =
      (weighted π e univ)⁻¹ * ∫⁻ z, F z ∂(π ⊗ₘ P) := by
  have : SigmaFinite (weighted π e) := by unfold weighted; infer_instance
  rw [clockLaw, Measure.compProd_smul_left, weighted_edge_law,
    lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_map hF (show Measurable (Function.diag : E → E × E) from measurable_id.prodMk measurable_id)]
  simp [Function.diag, hzero]

theorem slowed_local_integral (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e)
    (F : E × E → ℝ≥0∞) (hF : Measurable F) (hzero : ∀ x, F (x,x) = 0) (x : E) :
    (∫⁻ y, F (x,y) ∂slowed P e he x) =
      (↑((1 + e x)⁻¹) : ℝ≥0∞) * ∫⁻ y, F (x,y) ∂P x := by
  rw [slowed_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' x (f := fun y ↦ F (x,y)) (hF.comp measurable_prodMk_left), hzero]
  simp [smul_eq_mul]

/-- Choosing the original conditional edge energy as the excess holding time
bounds the conditional edge energy of the slowed kernel by one. -/
theorem slowed_local_energy_le_one (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e)
    (F : E × E → ℝ≥0∞) (hF : Measurable F) (hzero : ∀ x, F (x,x) = 0) (x : E)
    (hbound : (∫⁻ y, F (x,y) ∂P x) ≤ (e x : ℝ≥0∞)) :
    (∫⁻ y, F (x,y) ∂slowed P e he x) ≤ 1 := by
  rw [slowed_local_integral P e he F hF hzero]
  calc
    _ ≤ ↑((1 + e x)⁻¹) * (e x : ℝ≥0∞) := by gcongr
    _ ≤ ↑((1 + e x)⁻¹) * (↑(1 + e x) : ℝ≥0∞) := by gcongr; exact_mod_cast (le_add_self : e x ≤ 1 + e x)
    _ = 1 := by rw [← ENNReal.coe_mul, inv_mul_cancel₀ (weight_ne_zero _), ENNReal.coe_one]


/-- The current accumulated along the first `n` edges of a path. -/
def edgeSum {S : Type*} (g : S → S → ℝ) (X : ℕ → S) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, g (X i) (X (i+1))

theorem gradient_edgeSum {S : Type*} (v : S → ℝ) (X : ℕ → S) (n : ℕ) :
    edgeSum (fun x y ↦ v y - v x) X n = v (X n) - v (X 0) := by
  induction n with
  | zero => simp [edgeSum]
  | succ n ih => simp only [edgeSum, Finset.sum_range_succ] at ih ⊢; linarith

theorem residual_edgeSum {S : Type*} (g : S → S → ℝ) (v : S → ℝ)
    (X : ℕ → S) (n : ℕ) :
    edgeSum g X n =
      edgeSum (fun x y ↦ g x y - (v y - v x)) X n + (v (X n) - v (X 0)) := by
  unfold edgeSum
  rw [Finset.sum_sub_distrib]
  have ht := gradient_edgeSum v X n
  unfold edgeSum at ht
  rw [ht]
  ring

/-- Constancy on each holding interval transfers the actual sums path by
path, even if a transition in the embedded chain is itself a self-loop. -/
theorem edgeSum_at_clock {S : Type*} (g : S → S → ℝ) (hzero : ∀ x, g x x = 0)
    (X Y : ℕ → S) (τ : ℕ → ℕ) (hzeroτ : τ 0 = 0) (hτ : StrictMono τ)
    (hinterval : ∀ k j, τ k ≤ j → j < τ (k+1) → Y j = X k) (n : ℕ) :
    edgeSum g Y (τ n) = edgeSum g X n := by
  induction n with
  | zero => simp [edgeSum, hzeroτ]
  | succ n ih =>
    let m := τ (n+1) - τ n - 1
    have hlt : τ n < τ (n+1) := hτ (Nat.lt_succ_self n)
    have htime : τ (n+1) = τ n + m + 1 := by dsimp [m]; omega
    have hgap : (∑ i ∈ Finset.range m, g (Y (τ n + i)) (Y (τ n + i + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlt' := Finset.mem_range.mp hi
      rw [hinterval n (τ n + i) (by omega) (by omega),
        hinterval n (τ n + i + 1) (by omega) (by omega), hzero]
    have hlast : Y (τ n + m) = X n := hinterval n _ (by omega) (by omega)
    have hnext : Y (τ n + m + 1) = X (n+1) := by
      rw [← htime]
      exact hinterval (n+1) _ le_rfl (hτ (Nat.lt_succ_self _))
    unfold edgeSum at ih ⊢
    rw [show τ (n+1) = τ n + m + 1 from htime, Finset.sum_range_succ,
      Finset.sum_range_add, hgap, add_zero, hlast, hnext, ih, Finset.sum_range_succ]

/-- Crossing a threshold at some time no later than the horizon. -/
def crosses {Ω : Type*} (F : Ω → ℕ → ℝ) (n : ℕ) (b : ℝ) : Set Ω :=
  {ω | ∃ k ≤ n, b < |F ω k|}

theorem closure_under_bounded_gradients {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℕ → S) (g : S → S → ℝ)
    (v : ℕ → S → ℝ) (B err : ℕ → ℝ) (hv : ∀ l x, |v l x| ≤ B l)
    (herr : Tendsto err atTop (𝓝 0)) (N : ℕ → ℕ) (s : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    (hres : ∀ l, ∀ b > 0, ∀ η > 0, ∀ᶠ j in atTop,
      μ.real (crosses (fun ω ↦ edgeSum (fun x y ↦ g x y - (v l y - v l x)) (X ω))
        (N j) (b * s j)) ≤ err l / b^2 + η) :
    ∀ ε > 0, Tendsto (fun j ↦ μ.real (crosses (fun ω ↦ edgeSum g (X ω))
      (N j) (ε * s j))) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall (fun _ ↦ hb.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro η hη
  have hhalf : 0 < ε / 2 := by positivity
  have small : Tendsto (fun l ↦ err l / (ε / 2)^2) atTop (𝓝 0) := by
    simpa using herr.div_const ((ε / 2)^2)
  obtain ⟨l, hl⟩ := ((tendsto_order.1 small).2 (η / 2) (by positivity)).exists
  have hscale : ∀ᶠ j in atTop, 2 * B l ≤ (ε / 2) * s j :=
    ((tendsto_const_mul_atTop_of_pos hhalf).2 hs).eventually_ge_atTop (2 * B l)
  filter_upwards [hscale, hres l (ε/2) hhalf (η/2) (by positivity)] with j hscalej hj
  have hsub : crosses (fun ω ↦ edgeSum g (X ω)) (N j) (ε * s j) ⊆
      crosses (fun ω ↦ edgeSum (fun x y ↦ g x y - (v l y - v l x)) (X ω))
        (N j) ((ε/2) * s j) := by
    rintro ω ⟨k, hk, hig⟩
    refine ⟨k, hk, ?_⟩
    have heq := residual_edgeSum g (v l) (X ω) k
    change ε * s j < |edgeSum g (X ω) k| at hig
    change (ε/2) * s j < |edgeSum (fun x y ↦ g x y - (v l y - v l x)) (X ω) k|
    rw [heq] at hig
    have htriangle := abs_add_le (edgeSum (fun x y ↦ g x y - (v l y - v l x)) (X ω) k)
      (v l (X ω k) - v l (X ω 0))
    have hdiff := abs_sub (v l (X ω k)) (v l (X ω 0))
    linarith [hv l (X ω k), hv l (X ω 0)]
  have hprob := (measureReal_mono (μ := μ) hsub).trans hj
  linarith

/-- A random clock which is tight on the linear time scale preserves
uniform subdiffusivity in probability. The comparison hypothesis only
identifies currents at embedding times. -/
theorem transfer_through_tight_clock {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F G : Ω → ℕ → ℝ) (τ : Ω → ℕ → ℕ)
    (hmono : ∀ ω, Monotone (τ ω)) (hembed : ∀ ω k, F ω k = G ω (τ ω k))
    (htight : ∀ η > (0 : ℝ), ∃ K : ℕ, 0 < K ∧ ∀ᶠ n in atTop,
      μ.real {ω | K*n < τ ω n} < η)
    (hslow : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ μ.real (crosses G n
      (ε * Real.sqrt n))) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ μ.real (crosses F n
      (ε * Real.sqrt n))) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall (fun _ ↦ hb.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro η hη
  obtain ⟨K, hK, hc⟩ := htight (η / 2) (by positivity)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hroot : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKr
  have hKn : Tendsto (fun n : ℕ ↦ K*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (by simpa using Nat.mul_le_mul_right n hK)
  have hslowK := (hslow (ε / Real.sqrt K) (by positivity)).comp hKn
  have hh := (tendsto_order.1 hslowK).2 (η/2) (by positivity)
  filter_upwards [hc, hh] with n hn hsmall
  have hscale : ε / Real.sqrt K * Real.sqrt ((K*n : ℕ) : ℝ) = ε * Real.sqrt n := by
    rw [Nat.cast_mul, Real.sqrt_mul hKr.le, ← mul_assoc, div_mul_cancel₀ _ hroot.ne']
  change μ.real (crosses G (K*n) (ε / Real.sqrt K * Real.sqrt ((K*n : ℕ) : ℝ))) < _ at hsmall
  rw [hscale] at hsmall
  have hsub : crosses F n (ε * Real.sqrt n) ⊆
      {ω | K*n < τ ω n} ∪ crosses G (K*n) (ε * Real.sqrt n) := by
    rintro ω ⟨k, hk, hb⟩
    by_cases hd : K*n < τ ω n
    · exact Or.inl hd
    · exact Or.inr ⟨τ ω k, (hmono ω hk).trans (le_of_not_gt hd), by rwa [← hembed]⟩
  have hbound := (measureReal_mono (μ := μ) hsub).trans
    (measureReal_union_le (μ := μ) _ _)
  linarith

end QuenchedKV.Clock
end PartClock

section PartWeightedClock
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace QuenchedKV.WeightedClock

variable {E : Type*} [MeasurableSpace E]

/-- Unnormalised occupation integrals for a nonnegative observable. -/
noncomputable def occupation (P : Kernel E E) (f : E → ℝ≥0∞) (n : ℕ) (x : E) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, ∫⁻ y, f y ∂(P ^ i) x

private theorem measurable_occupation (P : Kernel E E) {f : E → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) : Measurable (occupation P f n) := by
  unfold occupation
  exact Finset.measurable_fun_sum _ fun _ _ ↦ hf.lintegral_kernel

private theorem occupation_succ (P : Kernel E E) {f : E → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) (x : E) : occupation P f (n + 1) x =
      f x + ∫⁻ y, occupation P f n y ∂P x := by
  simp only [occupation, Finset.sum_range_succ', lintegral_finsetSum _ (fun i _ ↦
    hf.lintegral_kernel (κ := P ^ i)), pow_zero]
  change _ + (∫⁻ y, f y ∂Measure.dirac x) = _
  rw [lintegral_dirac' x hf, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  exact Kernel.lintegral_comp (P ^ i) P x hf

/-- Snell's elementary recursion for the finite-time maximal inequality. -/
private noncomputable def obstacle (P : Kernel E E) (f : E → ℝ≥0∞) (c : ℝ≥0∞) :
    ℕ → E → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => (f x + ∫⁻ y, obstacle P f c n y ∂P x) - c

private theorem measurable_obstacle (P : Kernel E E) {f : E → ℝ≥0∞}
    (hf : Measurable f) (c : ℝ≥0∞) (n : ℕ) : Measurable (obstacle P f c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hf.add ih.lintegral_kernel).sub measurable_const

private theorem obstacle_mono (P : Kernel E E) (f : E → ℝ≥0∞) (c : ℝ≥0∞) :
    ∀ n x, obstacle P f c n x ≤ obstacle P f c (n+1) x := by
  intro n
  induction n with
  | zero => exact fun _ ↦ zero_le
  | succ n ih =>
    intro x
    exact tsub_le_tsub_right (add_le_add_right (lintegral_mono ih) _) _

private theorem occupation_le_obstacle (P : Kernel E E) [IsMarkovKernel P]
    {f : E → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) (n : ℕ) (x : E) :
    occupation P f n x ≤ obstacle P f c n x + n * c := by
  induction n generalizing x with
  | zero => simp [occupation, obstacle]
  | succ n ih =>
    rw [occupation_succ P hf, Nat.cast_succ, add_mul, one_mul]
    calc
      _ ≤ f x + ∫⁻ y, (obstacle P f c n y + n * c) ∂P x :=
        add_le_add_right (lintegral_mono ih) _
      _ = f x + (∫⁻ y, obstacle P f c n y ∂P x) + n * c := by
        rw [lintegral_add_left (measurable_obstacle P hf c n), lintegral_const, measure_univ,
          mul_one, add_assoc]
      _ ≤ obstacle P f c (n+1) x + c + n * c := add_le_add_left le_tsub_add _
      _ = _ := by ac_rfl

private theorem integral_row (P : Kernel E E) (π : Measure E) (hπ : P ∘ₘ π = π)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, g y ∂P x ∂π) = ∫⁻ y, g y ∂π := by
  calc
    _ = ∫⁻ y, g y ∂(P ∘ₘ π) := (Measure.lintegral_bind P.measurable.aemeasurable hg.aemeasurable).symm
    _ = _ := by rw [hπ]

private theorem obstacle_finite (P : Kernel E E) (π : Measure E) (hπ : P ∘ₘ π = π)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hfi : (∫⁻ y, f y ∂π) ≠ ∞) (c : ℝ≥0∞) (n : ℕ) :
    (∫⁻ y, obstacle P f c n y ∂π) ≠ ∞ := by
  induction n with
  | zero => simp [obstacle]
  | succ n ih =>
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfi, ih⟩)
    calc
      _ ≤ ∫⁻ x, (f x + ∫⁻ y, obstacle P f c n y ∂P x) ∂π :=
        lintegral_mono (fun _ ↦ tsub_le_self)
      _ = _ := by rw [lintegral_add_left hf, integral_row P π hπ (measurable_obstacle P hf c n)]

private theorem obstacle_weak_bound (P : Kernel E E) (π : Measure E) (hπ : P ∘ₘ π = π)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hfi : (∫⁻ y, f y ∂π) ≠ ∞) (c : ℝ≥0∞) (n : ℕ) :
    c * π {x | 0 < obstacle P f c n x} ≤ ∫⁻ x, f x ∂π := by
  cases n with
  | zero => simp [obstacle]
  | succ n =>
    let B := {x | 0 < obstacle P f c (n+1) x}
    have hm : MeasurableSet B := measurableSet_lt measurable_const (measurable_obstacle P hf c _)
    have hb x : obstacle P f c (n+1) x + B.indicator (fun _ ↦ c) x ≤
        f x + ∫⁻ y, obstacle P f c n y ∂P x := by
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        change 0 < (f x + ∫⁻ y, obstacle P f c n y ∂P x) - c at hx
        exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.mp hx).le).le
      · rw [Set.indicator_of_notMem hx, add_zero]
        exact tsub_le_self
    have hh := lintegral_mono (μ := π) hb
    rw [lintegral_add_left (measurable_obstacle P hf c _),
      lintegral_indicator_const hm, lintegral_add_left hf,
      integral_row P π hπ (measurable_obstacle P hf c n)] at hh
    have hh' : (∫⁻ x, obstacle P f c n x ∂π) + c * π B ≤
        (∫⁻ x, obstacle P f c n x ∂π) + ∫⁻ x, f x ∂π := by
      calc
        _ ≤ _ := add_le_add_left (lintegral_mono (obstacle_mono P f c n)) _
        _ ≤ _ := hh
        _ = _ := add_comm _ _
    exact (ENNReal.add_le_add_iff_left (obstacle_finite P π hπ hf hfi c n)).mp hh'

/-- Hopf's weak-(1,1) maximal inequality for the actual stationary Markov
kernel. The expectation is permitted to be unbounded as a function of the
initial state. The bound is uniform over every discrete time horizon. -/
theorem occupation_maximal (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    (hπ : P ∘ₘ π = π) {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfi : (∫⁻ y, f y ∂π) ≠ ∞) (c : ℝ≥0∞) :
    c * π {x | ∃ n : ℕ, n * c < occupation P f n x} ≤ ∫⁻ x, f x ∂π := by
  let B : ℕ → Set E := fun n ↦ {x | 0 < obstacle P f c n x}
  have hmon : Monotone B := monotone_nat_of_le_succ fun n x hx ↦
    (show 0 < obstacle P f c n x from hx).trans_le (obstacle_mono P f c n x)
  have hsub : {x | ∃ n : ℕ, n*c < occupation P f n x} ⊆ ⋃ n, B n := by
    rintro x ⟨n, hn⟩
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change 0 < obstacle P f c n x
    by_contra! hz
    have hz' := le_antisymm hz (zero_le)
    have h := occupation_le_obstacle P hf c n x
    rw [hz', zero_add] at h
    exact hn.not_ge h
  calc
    _ ≤ c * π (⋃ n, B n) := mul_le_mul_right (measure_mono hsub) _
    _ = ⨆ n, c * π (B n) := by rw [hmon.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ _ := iSup_le (obstacle_weak_bound P π hπ hf hfi c)

/-- Selecting a sufficiently accurate approximation at each index makes the
sum of its L¹ errors finite. The selected indices can be taken beyond n. -/
theorem exists_summable_selection {m : ℕ → ℝ≥0∞} (hm : Tendsto m atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, (∀ j, j ≤ φ j) ∧ (∑' j, m (φ j)) ≠ ∞ := by
  have hex (j : ℕ) : ∃ k, j ≤ k ∧ m k < (2⁻¹ : ℝ≥0∞)^j := by
    have hp : 0 < (2⁻¹ : ℝ≥0∞)^j := pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    exact ((eventually_ge_atTop j).and (hm.eventually_lt tendsto_const_nhds hp)).exists
  choose φ hφ hbound using hex
  refine ⟨φ, hφ, ne_top_of_le_ne_top ?_ (tsum_le_tsum fun j ↦ (hbound j).le)⟩
  rw [ENNReal.tsum_geometric_two]
  norm_num

/-- With summably small L¹ errors, the average starting at x is small
uniformly in time for almost every x. The proof uses Hopf and Borel--Cantelli
on a countable sequence of thresholds. -/
theorem ae_small_occupation (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    (hπ : P ∘ₘ π = π) (f : ℕ → E → ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (hs : (∑' j, ∫⁻ y, f j y ∂π) ≠ ∞) :
    ∀ᵐ x ∂π, ∀ c > (0 : ℝ≥0∞), ∀ᶠ j in atTop, ∀ n : ℕ, occupation P (f j) n x ≤ n * c := by
  let m : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ y, f j y ∂π
  have hfi (j : ℕ) : m j ≠ ∞ := ne_top_of_le_ne_top hs (le_tsum m j)
  have haux (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ∞) :
      ∀ᵐ x ∂π, ∀ᶠ j in atTop, ∀ n : ℕ, occupation P (f j) n x ≤ n*c := by
    let B : ℕ → Set E := fun j ↦ {x | ∃ n : ℕ, n*c < occupation P (f j) n x}
    have hbound (j : ℕ) : π (B j) ≤ c⁻¹ * m j := by
      have hb := occupation_maximal P π hπ (hf j) (hfi j) c
      change c * π (B j) ≤ m j at hb
      calc
        _ = c⁻¹ * (c * π (B j)) := (ENNReal.inv_mul_cancel_left hc0 hct).symm
        _ ≤ _ := mul_le_mul_right hb _
    have hb : (∑' j, π (B j)) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (tsum_le_tsum hbound)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) hs
    filter_upwards [ae_eventually_notMem hb] with x hx
    filter_upwards [hx] with j hj n
    exact le_of_not_gt (fun h ↦ hj ⟨n,h⟩)
  have hh (k : ℕ) : ∀ᵐ x ∂π, k ≠ 0 → ∀ᶠ j in atTop, ∀ n : ℕ,
      occupation P (f j) n x ≤ n*(k : ℝ≥0∞)⁻¹ := by
    by_cases hk : k = 0
    · exact .of_forall fun _ hh ↦ (hh hk).elim
    · exact (haux _ (by simp) (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hk))).mono
        fun _ h _ ↦ h
  filter_upwards [ae_all_iff.mpr hh] with x hx c hc
  obtain ⟨k, hk, hkc⟩ := ((eventually_gt_atTop 0).and
    (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt tendsto_const_nhds hc)).exists
  filter_upwards [hx k hk.ne'] with j hj n
  exact (hj n).trans (mul_le_mul_right hkc.le _)

/-- A state integral under a literal slowed transition is a two-point
mixture of the unslowed row integral and the value at the hold state. -/
theorem slowed_row_real (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e)
    {v : E → ℝ} (hv : Measurable v) (x : E) (hi : Integrable v (P x)) :
    (∫ y, v y ∂QuenchedKV.Clock.slowed P e he x) =
      (1 + (e x : ℝ))⁻¹ * (∫ y, v y ∂P x) + (e x : ℝ) * (1 + (e x : ℝ))⁻¹ * v x := by
  have hd : Integrable v (Measure.dirac x) :=
    integrable_dirac' hv.stronglyMeasurable (by simp)
  rw [Clock.slowed_apply, integral_add_measure (hi.smul_measure ENNReal.coe_ne_top) (hd.smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' v x hv.stronglyMeasurable]
  simp only [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, smul_eq_mul]

/-- The slowed resolvent of the negative divergence solves the weighted
resolvent equation on the original kernel. This is only a row identity;
no change of the path law is needed. -/
theorem static_weighted_resolvent (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e)
    {a : E → E → ℝ} (ha : Measurable (Function.uncurry a)) (hz : ∀ x, a x x = 0)
    {v : E → ℝ} (hv : Measurable v) (x : E) (hvi : Integrable v (P x))
    (hai : Integrable (a x) (P x)) (r : ℝ)
    (hres : v x - (∫ y, v y ∂Clock.slowed P e he x) =
      -(∫ y, a x y ∂Clock.slowed P e he x) - r * v x) :
    v x - (∫ y, v y ∂P x) = -(∫ y, a x y ∂P x) - (r * (1 + (e x : ℝ))) * v x := by
  have ham : Measurable (a x) := ha.comp measurable_prodMk_left
  rw [slowed_row_real P e he hv x hvi, slowed_row_real P e he ham x hai, hz, mul_zero, add_zero]
    at hres
  have hw : (1 : ℝ) + (e x : ℝ) ≠ 0 := by positivity
  field_simp [hw] at hres
  linarith only [hres]

/-- Cauchy--Schwarz with the holding weight in both factors yields a
single upper bound for all prefixes of the original path. -/
theorem weighted_prefix_sq_le (w u : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {k N : ℕ} (hN : 0 < N) (hk : k ≤ N) (r : ℝ) :
    (r * (∑ i ∈ Finset.range k, w i * u i) / Real.sqrt N)^2 ≤
      ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, w i) *
      (r^2 * ∑ i ∈ Finset.range N, w i * (u i)^2) := by
  have hpos (i : ℕ) : 0 ≤ w i * (u i)^2 := mul_nonneg (hw i) (sq_nonneg _)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range k)
    (f := w) (g := fun i ↦ w i * (u i)^2) (r := fun i ↦ w i * u i)
    (fun i _ ↦ hw i) (fun i _ ↦ hpos i) (fun i _ ↦ le_of_eq (by ring))
  have h₁ : (∑ i ∈ Finset.range k, w i) ≤ ∑ i ∈ Finset.range N, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ ↦ hw i)
  have h₂ : (∑ i ∈ Finset.range k, w i*(u i)^2) ≤ ∑ i ∈ Finset.range N, w i*(u i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ ↦ hpos i)
  have hbound := hcs.trans (mul_le_mul h₁ h₂
    (Finset.sum_nonneg (fun i _ ↦ hpos i)) (Finset.sum_nonneg (fun i _ ↦ hw i)))
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [div_pow, Real.sq_sqrt hn.le, div_eq_inv_mul, mul_pow]
  calc
    _ ≤ (N : ℝ)⁻¹ * (r^2 * ((∑ i ∈ Finset.range N, w i) *
        ∑ i ∈ Finset.range N, w i*(u i)^2)) := by gcongr
    _ = _ := by ring

/-- A weighted resolvent defect is uniformly negligible along the original
path whenever its stationary weighted L² budgets sum and the empirical
mean of the weight converges. Only the original path appears here. -/
theorem ae_uniform_weighted_drift {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (π : Measure E) (X : ℕ → Ω → E)
    (hX : ∀ i, MeasurePreserving (X i) ρ π) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (w : E → ℝ) (hw : ∀ x, 0 ≤ w x) (u : ℕ → E → ℝ)
    (hi : ∀ j, Integrable (fun x ↦ w x*(u j x)^2) π)
    (hs : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, w x*(u j x)^2 ∂π))
    (Z : ℝ) (hav : ∀ᵐ ω ∂ρ, Tendsto (fun j ↦ (N j : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (N j), w (X i ω)) atTop (𝓝 Z)) :
    ∀ᵐ ω ∂ρ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(∑ i ∈ Finset.range k, (N j : ℝ)⁻¹ * (w (X i ω)*u j (X i ω))) /
        Real.sqrt (N j)| < ε := by
  let W : ℕ → Ω → ℝ := fun j ω ↦ ((N j : ℝ)⁻¹)^2 *
    ∑ i ∈ Finset.range (N j), w (X i ω)*(u j (X i ω))^2
  have hcomp (j i : ℕ) : Integrable (fun ω ↦ w (X i ω)*(u j (X i ω))^2) ρ :=
    (hX i).integrable_comp_of_integrable (hi j)
  have hW (j : ℕ) : Integrable (W j) ρ :=
    (integrable_finsetSum _ (fun i _ ↦ hcomp j i)).const_mul _
  have hmean (j i : ℕ) : (∫ ω, w (X i ω)*(u j (X i ω))^2 ∂ρ) =
      ∫ x, w x*(u j x)^2 ∂π := by
    rw [← (hX i).map_eq]
    exact (integral_map (hX i).measurable.aemeasurable ((hX i).map_eq ▸ (hi j).1)).symm
  have hWmean (j : ℕ) : (∫ ω, W j ω ∂ρ) = (N j : ℝ)⁻¹ * ∫ x, w x*(u j x)^2 ∂π := by
    dsimp only [W]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hcomp j i)]
    simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn : (N j : ℝ) ≠ 0 := by exact_mod_cast (hN j).ne'
    field_simp
  have hW0 := QuenchedKV.Approximation.ae_tendsto_zero_of_summable_integral ρ W hW
    (fun j ω ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg
      (fun i _ ↦ mul_nonneg (hw _) (sq_nonneg _)))) (by simpa only [hWmean] using hs)
  filter_upwards [hW0, hav] with ω hω hωav ε hε
  have hlim := hωav.mul hω
  rw [mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 (ε^2) (sq_pos_of_pos hε)] with j hj k hk
  have hb := weighted_prefix_sq_le (fun i ↦ w (X i ω)) (fun i ↦ u j (X i ω))
    (fun i ↦ hw _) (hN j) hk (N j : ℝ)⁻¹
  rw [← Finset.mul_sum]
  exact ((sq_lt_sq).1 (hb.trans_lt hj)).trans_le (abs_of_pos hε).le

/-- The weighted L² budget required for the original paths is exactly the
normalising mass times the L² budget in the slowed resolvent space. -/
theorem original_integral_eq_mass_mul (π : Measure E) [IsProbabilityMeasure π]
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    (g : E → ℝ) : (∫ x, (1 + (e x : ℝ))*g x ∂π) =
      (Clock.weighted π e univ).toReal * ∫ x, g x ∂Clock.clockLaw π e := by
  have hz0 : Clock.weighted π e univ ≠ 0 := by rw [Clock.weighted_mass]; simp
  have hzt : Clock.weighted π e univ ≠ ∞ := by
    rw [Clock.weighted_mass]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfin⟩
  have hz : (Clock.weighted π e univ).toReal ≠ 0 := (ENNReal.toReal_pos hz0 hzt).ne'
  rw [Clock.clockLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hz, one_mul, Clock.weighted,
    integral_withDensity_eq_integral_smul (show Measurable (fun x ↦ 1+e x) from by fun_prop)]
  rfl

theorem original_integrable_of_clockLaw (π : Measure E) [IsProbabilityMeasure π]
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    {g : E → ℝ} (hg : Integrable g (Clock.clockLaw π e)) :
    Integrable (fun x ↦ (1 + (e x : ℝ))*g x) π := by
  have hz0 : Clock.weighted π e univ ≠ 0 := by rw [Clock.weighted_mass]; simp
  have hzt : Clock.weighted π e univ ≠ ∞ := by
    rw [Clock.weighted_mass]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfin⟩
  have hi : Integrable g (Clock.weighted π e) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hzt) (ENNReal.inv_ne_top.mpr hz0)).mp hg
  exact (integrable_withDensity_iff_integrable_smul (show Measurable (fun x ↦ 1+e x)
    from by fun_prop)).mp hi

open FixedStartKVTarget

/-- The nonnegative kernel occupation is the expected sum on the actual
canonical path law issued from x, including the deterministic initial state. -/
theorem fixedStart_occupation (P : Kernel E E) [IsMarkovKernel P] (x : E)
    {f : E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) : occupation P f n x =
      ∫⁻ ω, ∑ i ∈ Finset.range n, f (ω i) ∂fixedStartLaw P x := by
  unfold occupation
  rw [lintegral_finsetSum (f := fun (i : ℕ) (ω : ℕ → E) ↦ f (ω i)) _ (fun i _ ↦ hf.comp (measurable_pi_apply i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← PathKernel.coord_pow P x i, lintegral_map hf (measurable_pi_apply i)]
  rfl

/-- The path-law maximal estimate makes the full L² closure accessible
without any essential bound on the original local energy. -/
theorem fixedStart_occupation_selection (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) (hπ : P ∘ₘ π = π) (f : ℕ → E → ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (hm : Tendsto (fun j ↦ ∫⁻ y, f j y ∂π) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, (∀ j, j ≤ φ j) ∧ ∀ᵐ x ∂π, ∀ c > (0 : ℝ≥0∞), ∀ᶠ j in atTop, ∀ n : ℕ,
      (∫⁻ ω, ∑ i ∈ Finset.range n, f (φ j) (ω i) ∂fixedStartLaw P x) ≤ n * c := by
  obtain ⟨φ, hφ, hs⟩ := exists_summable_selection hm
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_small_occupation P π hπ (fun j ↦ f (φ j)) (fun j ↦ hf _) hs]
    with x hx c hc
  filter_upwards [hx c hc] with j hj n
  exact (fixedStart_occupation P x (hf _) n) ▸ hj n

omit [MeasurableSpace E] in
private theorem shift_coordinate (ω : ℕ → E) (n i : ℕ) :
    ((ErgodicTheory.shift ^[n]) ω) i = ω (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((ErgodicTheory.shift ^[n]) ω) (i+1) = _
    rw [ih]
    congr 1
    omega

/-- On the true fixed-start path space, weighted dyadic resolvent drifts
vanish uniformly over prefixes. The summability hypothesis is an ordinary
slowed-space L² resolvent estimate; all randomness uses the original P. -/
theorem fixedStart_weighted_resolvent_drift (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π))
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    (u : ℕ → E → ℝ) (hu : ∀ j, MemLp (u j) 2 (Clock.clockLaw π e))
    (hs : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, (u j x)^2 ∂Clock.clockLaw π e)) :
    ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ N j,
      |(∑ i ∈ Finset.range k, (N j : ℝ)⁻¹ * ((1 + (e (ω i) : ℝ))*u j (ω i))) /
        Real.sqrt (N j)| < ε := by
  let := Clock.clockLaw_probability π e hfin
  let w : E → ℝ := fun x ↦ 1 + (e x : ℝ)
  have hw : Integrable w π := by
    simpa only [w, mul_one] using original_integrable_of_clockLaw π e he hfin
      (g := fun _ ↦ (1 : ℝ)) (integrable_const 1)
  have hm (i : ℕ) : MeasurePreserving (fun ω : ℕ → E ↦ ω i) (pathLaw P π) π :=
    ⟨measurable_pi_apply i, PathKernel.coord_stationary P π hπ i⟩
  have hwpath : Integrable (fun ω : ℕ → E ↦ w (ω 0)) (pathLaw P π) :=
    (hm 0).integrable_comp_of_integrable hw
  have hav : ∀ᵐ ω ∂pathLaw P π, Tendsto (fun j ↦ (N j : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (N j), w (ω i)) atTop (𝓝 (∫ ω : ℕ → E, w (ω 0) ∂pathLaw P π)) := by
    filter_upwards [ErgodicTheory.ae_birkhoff herg hwpath] with ω hω
    simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul, shift_coordinate, zero_add,
      Function.comp_def] using hω.comp hNt
  have hsu : Summable (fun j ↦ (N j : ℝ)⁻¹ * ∫ x, w x*(u j x)^2 ∂π) := by
    convert hs.mul_left (Clock.weighted π e univ).toReal using 1
    funext j
    rw [show (∫ x, w x*(u j x)^2 ∂π) = _ from
      original_integral_eq_mass_mul π e he hfin (fun x ↦ (u j x)^2)]
    ring
  apply ErgodicTheory.trajectory_disintegration (historyKernel P) π
  exact ae_uniform_weighted_drift (pathLaw P π) π (fun i ω ↦ ω i) hm N hN w
    (fun x ↦ by dsimp [w]; positivity) u
    (fun j ↦ original_integrable_of_clockLaw π e he hfin ((hu j).integrable_sq))
    hsu _ hav

/-- The excess in the holding weight is the conditional second moment.
The Bochner integral is defined everywhere and agrees with the genuine
conditional second moment on all integrable rows. -/
noncomputable def excess (P : Kernel E E) (g : E × E → ℝ) (x : E) : ℝ≥0 :=
  (∫ y, (g (x,y))^2 ∂P x).toNNReal

theorem measurable_excess (P : Kernel E E) [IsSFiniteKernel P] {g : E × E → ℝ}
    (hg : Measurable g) : Measurable (excess P g) :=
  ((hg.stronglyMeasurable.pow 2).integral_kernel_prod_right' (κ := P)).measurable.real_toNNReal

theorem coe_excess (P : Kernel E E) (g : E × E → ℝ) (x : E) :
    (excess P g x : ℝ) = ∫ y, (g (x,y))^2 ∂P x :=
  Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)

theorem excess_lintegral_eq (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (g : KernelOperator.EdgeL2 P π) :
    (∫⁻ x, (excess P g x : ℝ≥0∞) ∂π) = ENNReal.ofReal (‖g‖^2) := by
  have hi := (Lp.memLp g).integrable_sq
  have hx := (Measure.integrable_compProd_iff hi.1).mp hi
  have hr : Integrable (fun x ↦ ∫ y, g (x,y)^2 ∂P x) π := by
    simpa only [Real.norm_eq_abs, abs_sq] using hx.2
  change (∫⁻ x, ENNReal.ofReal (∫ y, g (x,y)^2 ∂P x) ∂π) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hr
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _), ← Measure.integral_compProd hi,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem residual_local_energy (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (g a : KernelOperator.EdgeL2 P π)
    (v : E → ℝ) (B : ℝ) (hv : ∀ x, |v x| ≤ B)
    (hrep : ∀ᵐ z ∂π ⊗ₘ P, a z = g z - (v z.2 - v z.1)) :
    ∀ᵐ x ∂π, (∫ y, (a (x,y))^2 ∂P x) ≤
      (2 + 8*B^2) * (1 + (excess P g x : ℝ)) := by
  have hg := (Lp.memLp g).integrable_sq
  have ha := (Lp.memLp a).integrable_sq
  have hgi := ((Measure.integrable_compProd_iff hg.1).mp hg).1
  have hai := ((Measure.integrable_compProd_iff ha.1).mp ha).1
  filter_upwards [hgi, hai, Measure.ae_ae_of_ae_compProd hrep] with x hx ax hr
  have hpoint : ∀ᵐ y ∂P x, (a (x,y))^2 ≤ 2*(g (x,y))^2 + 8*B^2 := by
    filter_upwards [hr] with y hy
    rw [hy]
    have ht := (abs_sub (v y) (v x)).trans (add_le_add (hv y) (hv x))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hsq
    nlinarith only [hsq, sq_nonneg (g (x,y)+(v y-v x))]
  have hh := integral_mono_ae ax ((hx.const_mul 2).add (integrable_const (8*B^2))) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add (hx.const_mul 2) (integrable_const (8*B^2)), integral_const_mul] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  rw [coe_excess]
  nlinarith only [hh, mul_nonneg (sq_nonneg B) (integral_nonneg (μ := P x) fun y ↦ sq_nonneg (g (x,y))),
    sq_nonneg B]

/-- A slowed-space resolvent sequence has representatives in the original
L² space. Their weighted square integrals are summable with the same
resolvent coefficients. -/
theorem original_resolvent_classes (π : Measure E) [IsProbabilityMeasure π]
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    (u : ℕ → KernelOperator.StateL2 (Clock.clockLaw π e)) (r : ℕ → ℝ)
    (hs : Summable (fun j ↦ r j * ‖u j‖^2)) :
    ∃ v : ℕ → KernelOperator.StateL2 π,
      (∀ j, (v j : E → ℝ) =ᵐ[π] (u j : E → ℝ)) ∧
      (∀ j, Integrable (fun x ↦ (1+(e x : ℝ))*(v j x)^2) π) ∧
      Summable (fun j ↦ r j * ∫ x, (1+(e x : ℝ))*(v j x)^2 ∂π) := by
  have hi (j : ℕ) := original_integrable_of_clockLaw π e he hfin (Lp.memLp (u j)).integrable_sq
  have hu (j : ℕ) : MemLp (u j : E → ℝ) 2 π := by
    apply (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable (u j)).aestronglyMeasurable).mpr
    apply (hi j).mono' ((Lp.stronglyMeasurable (u j)).pow 2).aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.pow_apply, Real.norm_eq_abs, abs_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by have ht : 0 ≤ (e x : ℝ) := (e x).2; linarith)
  let v : ℕ → KernelOperator.StateL2 π := fun j ↦ (hu j).toLp (u j)
  have hv (j : ℕ) : (v j : E → ℝ) =ᵐ[π] (u j : E → ℝ) := (hu j).coeFn_toLp
  have heq (j : ℕ) : (fun x ↦ (1+(e x : ℝ))*(u j x)^2) =ᵐ[π]
      fun x ↦ (1+(e x : ℝ))*(v j x)^2 := by
    filter_upwards [hv j] with x hx
    rw [hx]
  refine ⟨v, hv, fun j ↦ (hi j).congr (heq j), ?_⟩
  convert hs.mul_left (Clock.weighted π e univ).toReal using 1
  funext j
  rw [← integral_congr_ae (heq j), original_integral_eq_mass_mul π e he hfin,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  ring

/-- The antisymmetric weighted field occurring in the occupation proof is
an actual L² class whenever the local conditional energy is bounded by a
constant multiple of the holding weight. -/
theorem exists_weighted_edge (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (a : KernelOperator.EdgeL2 P π) (u : KernelOperator.StateL2 π) (w : E → ℝ) (B : ℝ)
    (ha : ∀ᵐ z ∂π ⊗ₘ P, a z.swap = -a z)
    (he : ∀ᵐ x ∂π, (∫ y, a (x,y)^2 ∂P x) ≤ B*w x)
    (hi : Integrable (fun x ↦ w x*u x^2) π) :
    ∃ b : KernelOperator.EdgeL2 P π,
      (∀ᵐ z ∂π ⊗ₘ P, b z = (u z.1+u z.2)*a z) ∧
      (∀ᵐ z ∂π ⊗ₘ P, b z.swap = -b z) := by
  let F := fun z : E × E ↦ u z.1*a z
  have hFm : StronglyMeasurable F :=
    ((Lp.stronglyMeasurable u).comp_measurable measurable_fst).mul (Lp.stronglyMeasurable a)
  have hfi := (Lp.memLp a).integrable_sq
  have hrow := ((Measure.integrable_compProd_iff hfi.1).mp hfi).1
  have hlocal : Integrable (fun x ↦ u x^2 * ∫ y, a (x,y)^2 ∂P x) π := by
    apply (hi.const_mul B).mono'
    · exact (((Lp.stronglyMeasurable u).pow 2).mul
        (((Lp.stronglyMeasurable a).pow 2).integral_kernel_prod_right' (κ := P))).aestronglyMeasurable
    · filter_upwards [he] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]
      calc
        _ ≤ u x^2 * (B*w x) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ = _ := by ring
  have hF : MemLp F 2 (π ⊗ₘ P) := by
    apply (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr
    apply (Measure.integrable_compProd_iff ((hFm.pow 2).aestronglyMeasurable)).mpr
    constructor
    · filter_upwards [hrow] with x hx
      simpa only [F, Pi.pow_apply, mul_pow] using hx.const_mul (u x^2)
    · simpa only [F, Pi.pow_apply, mul_pow, Real.norm_eq_abs, abs_mul, abs_sq, integral_const_mul] using hlocal
  have hflip : MeasurePreserving Prod.swap (π ⊗ₘ P) (π ⊗ₘ P) := ⟨measurable_swap, hs⟩
  let H := fun z : E × E ↦ (u z.1+u z.2)*a z
  have Hmem : MemLp H 2 (π ⊗ₘ P) := by
    apply MemLp.ae_eq (hf_Lp := hF.sub (hF.comp_measurePreserving hflip))
    filter_upwards [ha] with z hz
    change u z.1*a z - u z.2*a z.swap = _
    dsimp only [H]
    rw [hz]
    ring
  let b := Hmem.toLp H
  have hb : (b : E × E → ℝ) =ᵐ[π ⊗ₘ P] H := Hmem.coeFn_toLp
  refine ⟨b, hb, ?_⟩
  filter_upwards [hb, hflip.quasiMeasurePreserving.ae hb, ha] with z hz hswap hzanti
  change b z.swap = H z.swap at hswap
  rw [hswap, hz]
  dsimp [H]
  rw [hzanti]
  ring

/-- Choosing this representative changes an antisymmetric edge class only
on an edge-null set, and makes the diagonal vanish pointwise. -/
noncomputable def antisymmetricRepresentative (a : E × E → ℝ) (z : E × E) : ℝ :=
  (a z - a z.swap) / 2

private theorem anti_measurable {a : E × E → ℝ} (ha : Measurable a) :
    Measurable (antisymmetricRepresentative a) :=
  (ha.sub (ha.comp measurable_swap)).div_const _

private theorem representative_eq (P : Kernel E E) (π : Measure E) (a : E × E → ℝ)
    (ha : ∀ᵐ z ∂π ⊗ₘ P, a z.swap = -a z) :
    antisymmetricRepresentative a =ᵐ[π ⊗ₘ P] a := by
  filter_upwards [ha] with z hz
  rw [antisymmetricRepresentative, hz]
  ring

/-- L² antisymmetric edge fields are carried into the slowed edge space
by selecting a representative vanishing on every diagonal point. -/
theorem slowed_antisymmetric_class (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (e : E → ℝ≥0) (he : Measurable e) (a : KernelOperator.EdgeL2 P π)
    (ha : ∀ᵐ z ∂π ⊗ₘ P, a z.swap = -a z) :
    ∃ b : KernelOperator.EdgeL2 (Clock.slowed P e he) (Clock.clockLaw π e),
      ((b : E × E → ℝ) =ᵐ[Clock.clockLaw π e ⊗ₘ Clock.slowed P e he] antisymmetricRepresentative a) ∧
      (∀ᵐ z ∂Clock.clockLaw π e ⊗ₘ Clock.slowed P e he, b z.swap = -b z) := by
  let A := antisymmetricRepresentative (a : E × E → ℝ)
  have hm : Measurable A := anti_measurable (Lp.stronglyMeasurable a).measurable
  have hm2 : Measurable (fun z ↦ ENNReal.ofReal ((A z)^2)) := (hm.pow_const 2).ennreal_ofReal
  have hzero (x : E) : ENNReal.ofReal ((A (x,x))^2) = 0 := by simp [A, antisymmetricRepresentative]
  have hi : MemLp A 2 (π ⊗ₘ P) :=
    MemLp.ae_eq (representative_eq P π a ha).symm (Lp.memLp a)
  have hp := (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ sq_nonneg (A z))).mp
    hi.integrable_sq.hasFiniteIntegral
  have hz0 : Clock.weighted π e univ ≠ 0 := by rw [Clock.weighted_mass]; simp
  have hslo : MemLp A 2 (Clock.clockLaw π e ⊗ₘ Clock.slowed P e he) := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ sq_nonneg (A z))).mpr
    rw [Clock.normalized_edge_integral P π e he _ hm2 hzero]
    exact (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hz0) hp.ne).lt_top
  let b := hslo.toLp A
  have hb : (b : E × E → ℝ) =ᵐ[Clock.clockLaw π e ⊗ₘ Clock.slowed P e he] A := hslo.coeFn_toLp
  refine ⟨b, hb, ?_⟩
  have hmflip : MeasurePreserving Prod.swap
      (Clock.clockLaw π e ⊗ₘ Clock.slowed P e he) (Clock.clockLaw π e ⊗ₘ Clock.slowed P e he) :=
    ⟨measurable_swap, Clock.slowed_edge_symmetry P π hs e he⟩
  filter_upwards [hb, hmflip.quasiMeasurePreserving.ae hb] with z hz hswap
  change b z.swap = A z.swap at hswap
  rw [hz, hswap]
  dsimp [A, antisymmetricRepresentative]
  rw [Prod.swap_swap]
  ring

private theorem integrable_from_slowed_row (P : Kernel E E) (e : E → ℝ≥0) (he : Measurable e)
    {v : E → ℝ} (x : E) (hi : Integrable v (Clock.slowed P e he x)) : Integrable v (P x) := by
  rw [Clock.slowed_apply, integrable_add_measure] at hi
  apply (integrable_smul_measure (c := (↑((1+e x)⁻¹) : ℝ≥0∞)) _ ENNReal.coe_ne_top).mp hi.1
  exact_mod_cast (inv_ne_zero (by positivity : (1 + e x : ℝ≥0) ≠ 0))

/-- Any slowed resolvent with the canonical antisymmetric edge source
solves the required weighted equation under the original stationary law.
Both are literal integrals against the given kernels. -/
theorem original_resolvent_row_ae (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    (a : KernelOperator.EdgeL2 P π) (ha : ∀ᵐ z ∂π ⊗ₘ P, a z.swap = -a z)
    (b : KernelOperator.EdgeL2 (Clock.slowed P e he) (Clock.clockLaw π e))
    (hb : (b : E × E → ℝ) =ᵐ[Clock.clockLaw π e ⊗ₘ Clock.slowed P e he]
      antisymmetricRepresentative a)
    (u : KernelOperator.StateL2 (Clock.clockLaw π e)) (r : ℝ)
    (hres : ∀ᵐ x ∂Clock.clockLaw π e, u x - (∫ y, u y ∂Clock.slowed P e he x) =
      -(∫ y, b (x,y) ∂Clock.slowed P e he x) - r*u x) :
    ∀ᵐ x ∂π, u x - (∫ y, u y ∂P x) = -(∫ y, a (x,y) ∂P x) - (r*(1+(e x : ℝ)))*u x := by
  let : IsProbabilityMeasure (Clock.clockLaw π e) := Clock.clockLaw_probability π e hfin
  have hinv := Clock.slowed_invariant P π hs e he hfin
  have hui : Integrable (u : E → ℝ) ((Clock.slowed P e he) ∘ₘ Clock.clockLaw π e) := by
    rw [hinv]
    exact (Lp.memLp u).integrable (by norm_num)
  have hrowu := Measure.ae_integrable_of_integrable_comp hui
  have heq := representative_eq P π a ha
  have hac := MemLp.ae_eq heq.symm (Lp.memLp a)
  have hai := hac.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hrowa := ((Measure.integrable_compProd_iff hai.1).mp hai).1
  have hslow := (Clock.clockLaw_ae_iff π e he hfin _).mp
    ((hres.and hrowu).and (Measure.ae_ae_of_ae_compProd hb))
  filter_upwards [hslow, hrowa, Measure.ae_ae_of_ae_compProd heq] with x hx haI haE
  have hh := hx.1.1
  rw [integral_congr_ae hx.2] at hh
  have hA := anti_measurable (Lp.stronglyMeasurable a).measurable
  have horig := static_weighted_resolvent P e he
    (a := fun x y ↦ antisymmetricRepresentative a (x,y)) hA
    (fun x ↦ by simp [antisymmetricRepresentative]) (Lp.stronglyMeasurable u).measurable
    x (integrable_from_slowed_row P e he x hx.1.2) haI r hh
  rw [← integral_congr_ae haE]
  exact horig

/-- The abstract Riesz-space resolvent and its pointwise original equation
are witnessed by the same function, for every positive parameter. -/
theorem original_resolvent_choice (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ∞)
    (a : KernelOperator.EdgeL2 P π) (ha : ∀ᵐ z ∂π ⊗ₘ P, a z.swap = -a z) :
    ∃ b : KernelOperator.EdgeL2 (Clock.slowed P e he) (Clock.clockLaw π e),
      (∀ᵐ z ∂Clock.clockLaw π e ⊗ₘ Clock.slowed P e he, b z.swap = -b z) ∧
      ∀ r > (0 : ℝ), ∃ u : KernelOperator.StateL2 (Clock.clockLaw π e),
      (∀ᵐ x ∂π, u x - (∫ y, u y ∂P x) =
        -(∫ y, a (x,y) ∂P x) - (r*(1+(e x : ℝ)))*u x) ∧
      (haveI := Clock.clockLaw_probability π e hfin
       (1+r) • u - KernelOperator.markov (Clock.slowed P e he) (Clock.clockLaw π e)
           (Clock.slowed_invariant P π hs e he hfin) u =
         -KernelOperator.conditionalRow (Clock.slowed P e he) (Clock.clockLaw π e) b) := by
  let : IsProbabilityMeasure (Clock.clockLaw π e) := Clock.clockLaw_probability π e hfin
  let Q := Clock.slowed P e he
  let μ := Clock.clockLaw π e
  obtain ⟨b,hb,hab⟩ := slowed_antisymmetric_class P π hs e he a ha
  refine ⟨b, hab, fun r hr ↦ ?_⟩
  have hi := Clock.slowed_invariant P π hs e he hfin
  obtain ⟨u, heq, hrow⟩ := KernelOperator.resolvent_exists_ae Q μ hi hr
    (-KernelOperator.conditionalRow Q μ b)
  refine ⟨u, original_resolvent_row_ae P π hs e he hfin a ha b hb u r ?_, heq⟩
  filter_upwards [hrow, Lp.coeFn_neg (KernelOperator.conditionalRow Q μ b),
    KernelOperator.conditionalRow_ae Q μ b] with x hx hn hb'
  rw [hx, hn, Pi.neg_apply, hb']

/-- The average defined by repeated pushforward of the point mass equals
the Bochner integral against the normalized occupation measure. -/
theorem occupationAverage_eq_integral (P : Kernel E E) [IsMarkovKernel P] (x : E)
    (f : E → ℝ) (n : ℕ) (hi : ∀ k ∈ Finset.range n, Integrable f ((P^k) x)) :
    ErgodicTheory.occupationAverage P (Measure.dirac x) f n =
      ∫ y, f y ∂OccupationLimit.occupation P n x := by
  rw [ErgodicTheory.occupationAverage, OccupationLimit.occupation_integral P n x f hi]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [← PathKernel.coord_iterate P (Measure.dirac x) k, PathKernel.coord_pow]

private theorem integral_occupation_le (P : Kernel E E) (x : E) (n : ℕ)
    {f : E → ℝ} (hf : Measurable f) (hnn : ∀ y, 0 ≤ f y) {c : ℝ} (hc : 0 ≤ c)
    (h : occupation P (fun y ↦ ENNReal.ofReal (f y)) n x ≤ n * ENNReal.ofReal c) :
    (∫ y, f y ∂OccupationLimit.occupation P n x) ≤ c := by
  cases n with
  | zero => simpa [OccupationLimit.occupation] using hc
  | succ n =>
    have hN : ((n+1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hNt : ((n+1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hf.aestronglyMeasurable,
      OccupationLimit.occupation, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top _).trans_eq (ENNReal.toReal_ofReal hc)
    calc
      _ ≤ ((n+1 : ℕ) : ℝ≥0∞)⁻¹ * (((n+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal c) := mul_le_mul_right h _
      _ = _ := ENNReal.inv_mul_cancel_left hN hNt

/-- Pointwise Dunford--Schwartz for nonnegative L¹ functions and the
genuine expected occupation measure. Bounded path averages give the
truncated limits. Hopf controls the tails at almost every fixed start,
uniformly over all observation horizons. -/
theorem ae_occupationIntegral_integrable (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π))
    {f : E → ℝ} (hm : Measurable f) (hf : Integrable f π) (hn : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂π, Tendsto (fun n ↦ ∫ y, f y ∂OccupationLimit.occupation P n x) atTop
      (𝓝 (∫ y, f y ∂π)) := by
  let t : ℕ → E → ℝ := fun k x ↦ min (f x) k
  let d : ℕ → E → ℝ := fun k x ↦ f x - t k x
  have htm k : Measurable (t k) := hm.min measurable_const
  have hdm k : Measurable (d k) := hm.sub (htm k)
  have htn k x : 0 ≤ t k x := le_min (hn x) (Nat.cast_nonneg _)
  have hdn k x : 0 ≤ d k x := sub_nonneg.mpr (min_le_left _ _)
  have hdb k x : ‖d k x‖ ≤ f x := by
    rw [Real.norm_of_nonneg (hdn _ _)]
    exact sub_le_self _ (htn k x)
  have htb k x : ‖t k x‖ ≤ k := by
    rw [Real.norm_of_nonneg (htn _ _)]
    exact min_le_right _ _
  have hti k : Integrable (t k) π := Integrable.of_bound (htm k).aestronglyMeasurable k (.of_forall (htb k))
  have hdi k : Integrable (d k) π := hf.sub (hti k)
  have hdlim : Tendsto (fun k ↦ ∫ x, d k x ∂π) atTop (𝓝 0) := by
    have hx (x : E) : Tendsto (fun k ↦ d k x) atTop (𝓝 0) := by
      obtain ⟨k, hk⟩ := exists_nat_ge (f x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hkn
      have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      simp [d, t, min_eq_left (hk.trans hkn')]
    have h := tendsto_integral_of_dominated_convergence (μ := π) (f := fun _ ↦ (0:ℝ))
      f (fun k ↦ (hdm k).aestronglyMeasurable) hf (fun k ↦ .of_forall (hdb k)) (.of_forall hx)
    simpa using h
  have htail : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (d k x) ∂π) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hdlim
    simpa only [ENNReal.ofReal_zero, ofReal_integral_eq_lintegral_ofReal (hdi _) (.of_forall (hdn _))] using h
  obtain ⟨φ,hφ, hφs⟩ := exists_summable_selection htail
  have hφt : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hor (k : ℕ) : ∀ᵐ x ∂π, Tendsto
      (fun n ↦ ∫ y, t k y ∂OccupationLimit.occupation P n x) atTop (𝓝 (∫ y, t k y ∂π)) := by
    have hh := ErgodicTheory.ae_fixedStart_occupationAverage P π hπ herg (htm k)
      (k:ℝ) (Nat.cast_nonneg _) (.of_forall (htb k))
    filter_upwards [hh, ae_all_iff.mpr (OccupationLimit.invariant_integrable_rows P π hπ
      (t k) (hti k))] with x hx hy
    exact hx.congr' (.of_forall (fun n ↦ occupationAverage_eq_integral P x _ n (fun i _ ↦ hy i)))
  have hat (g : E → ℝ) (hg : Integrable g π) : ∀ᵐ x ∂π, ∀ n : ℕ, 0 < n →
      Integrable g (OccupationLimit.occupation P n x) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hp : 0 < n
    · exact (OccupationLimit.ae_integrable_occupation P π hπ g hg n hp).mono (fun _ h _ ↦ h)
    · exact .of_forall (fun _ h ↦ (hp h).elim)
  have hmax := ae_small_occupation P π hπ (fun j x ↦ ENNReal.ofReal (d (φ j) x))
    (fun j ↦ (hdm _).ennreal_ofReal) hφs
  filter_upwards [hmax, ae_all_iff.mpr hor, hat f hf, ae_all_iff.mpr (fun k ↦ hat (t k) (hti k))]
    with x hsup htrunc hx hxt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : 0 < ε/4 := by positivity
  have hsm := hsup (ENNReal.ofReal (ε/4)) (ENNReal.ofReal_pos.mpr hc)
  have hmean := (hdlim.comp hφt).eventually_lt tendsto_const_nhds hc
  obtain ⟨j, hmaxj, hmeanj⟩ := (hsm.and hmean).exists
  have hsch : ∀ n, (∫ y, d (φ j) y ∂OccupationLimit.occupation P n x) ≤ ε/4 :=
    fun n ↦ integral_occupation_le P x n (hdm _) (hdn _) hc.le (hmaxj n)
  have hg := (Metric.tendsto_nhds.mp (htrunc (φ j))) (ε/4) hc
  filter_upwards [hg, eventually_gt_atTop 0] with n hong npos
  rw [Real.dist_eq] at hong ⊢
  have h1 : (∫ y, d (φ j) y ∂OccupationLimit.occupation P n x) =
      (∫ y, f y ∂OccupationLimit.occupation P n x) - ∫ y, t (φ j) y ∂OccupationLimit.occupation P n x :=
    integral_sub (hx n npos) (hxt (φ j) n npos)
  have h2 : (∫ y, d (φ j) y ∂π) = (∫ y, f y ∂π) - ∫ y, t (φ j) y ∂π :=
    integral_sub hf (hti _)
  change (∫ y, d (φ j) y ∂π) < ε/4 at hmeanj
  have hdπ : 0 ≤ ∫ y, d (φ j) y ∂π := integral_nonneg (hdn _)
  have hdx : 0 ≤ ∫ y, d (φ j) y ∂OccupationLimit.occupation P n x := integral_nonneg (hdn _)
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hong).1], by linarith [(abs_lt.mp hong).2, hsch n]⟩

/-- Real L¹ pointwise ergodic theorem for the Cesàro averages of the
iterated original Markov kernel started from the point mass at x. -/
theorem ae_occupationAverage_integrable (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π))
    {f : E → ℝ} (hm : Measurable f) (hf : Integrable f π) (hn : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂π, Tendsto (fun n ↦ ErgodicTheory.occupationAverage P (Measure.dirac x) f n) atTop
      (𝓝 (∫ y, f y ∂π)) := by
  filter_upwards [ae_occupationIntegral_integrable P π hπ herg hm hf hn,
    ae_all_iff.mpr (OccupationLimit.invariant_integrable_rows P π hπ f hf)] with x hx hi
  exact hx.congr' (.of_forall (fun n ↦ (occupationAverage_eq_integral P x f n (fun i _ ↦ hi i)).symm))

end QuenchedKV.WeightedClock
end PartWeightedClock

section PartStoppedBracket
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace QuenchedKV.IntervalMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Exact second moment of a deterministic interval of a row martingale. -/
theorem integral_interval_sq (A : AlphaRAR.MartDiffArray P) (n a j : ℕ) :
    (∫ ω, (A.partialSum n (a+j) ω - A.partialSum n a ω)^2 ∂P) =
      ∑ i ∈ Finset.range j, ∫ ω, (A.d n (a+i) ω)^2 ∂P := by
  let F : Filtration ℕ mΩ := ⟨fun i ↦ A.𝓕 n (a+i),
    fun _ _ h ↦ (A.𝓕 n).mono (Nat.add_le_add_left h a), fun i ↦ (A.𝓕 n).le (a+i)⟩
  have hM := A.martingale_partialSum n
  have hshift : Martingale (fun i ↦ A.partialSum n (a+i)) F P :=
    ⟨fun i ↦ hM.1 (a+i), fun i j h ↦ hM.2 (a+i) (a+j) (Nat.add_le_add_left h a)⟩
  have ha (i : ℕ) : StronglyMeasurable[F i] (A.partialSum n a) :=
    (hM.1 a).mono ((A.𝓕 n).mono (Nat.le_add_right a i))
  have hfixed : Martingale (fun _ ↦ A.partialSum n a) F P :=
    ⟨ha, fun i _ _ ↦ Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (F.le i) (ha i) (hM.integrable a))⟩
  have h2 (i : ℕ) : MemLp (A.partialSum n i) 2 P :=
    memLp_finsetSum _ fun k _ ↦ A.memLp n k
  have h := AlphaRAR.integral_sq_eq_sum_integral_increment_sq (hshift.sub hfixed)
    (fun i ↦ (h2 (a+i)).sub (h2 a)) (by simp) j
  change (∫ ω, (A.partialSum n (a+j) ω - A.partialSum n a ω)^2 ∂P) = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  simp [AlphaRAR.MartDiffArray.partialSum, ← Nat.add_assoc, Finset.sum_range_succ]

/-- Any interval contained in a row has second moment bounded by the expected
predictable bracket of that entire row. -/
theorem integral_interval_sq_le_predVar (A : AlphaRAR.MartDiffArray P)
    (n a j : ℕ) (haj : a+j ≤ A.k n) :
    (∫ ω, (A.partialSum n (a+j) ω - A.partialSum n a ω)^2 ∂P) ≤
      ∫ ω, A.predVar n ω ∂P := by
  rw [integral_interval_sq]
  have hp : (∫ ω, A.predVar n ω ∂P) =
      ∑ i ∈ Finset.range (A.k n), ∫ ω, (A.d n i ω)^2 ∂P := by
    unfold AlphaRAR.MartDiffArray.predVar
    rw [integral_finsetSum _ (fun i _ ↦ (show Integrable (A.condVar n i) P from integrable_condExp))]
    exact Finset.sum_congr rfl (fun i _ ↦ integral_condExp ((A.𝓕 n).le i))
  rw [hp]
  have hnn (i : ℕ) : 0 ≤ ∫ ω, (A.d n i ω)^2 ∂P := integral_nonneg (fun _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range (a+j), ∫ ω, (A.d n i ω)^2 ∂P := by
      rw [Finset.sum_range_add]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ ↦ hnn i))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono haj)
      (fun i _ _ ↦ hnn i)

/-- The same estimate with arbitrary ordered block endpoints. -/
theorem integral_block_sq_le_predVar (A : AlphaRAR.MartDiffArray P)
    (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ A.k n) :
    (∫ ω, (A.partialSum n b ω - A.partialSum n a ω)^2 ∂P) ≤
      ∫ ω, A.predVar n ω ∂P := by
  have h := integral_interval_sq_le_predVar A n a (b-a) (by omega)
  simpa only [Nat.add_sub_of_le hab] using h

end QuenchedKV.IntervalMoments

namespace QuenchedKV.IntervalMoments

open FixedStartKVTarget ErgodicTheory ScalarBridge

variable {E : Type*} [MeasurableSpace E]
variable (K : Kernel E E) [IsMarkovKernel K]

/-- The normalized partial martingale built from the actual successive-state edges. -/
noncomputable def normalizedPartialSum (d : E × E → ℝ) (n j : ℕ) (ω : ℕ → E) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range j, edgeValue d i ω

theorem memLp_normalizedPartialSum (x : E) (d : E × E → ℝ)
    (h2 : ∀ i, MemLp (edgeValue d i) 2 (fixedStartLaw K x)) (n j : ℕ) :
    MemLp (normalizedPartialSum d n j) 2 (fixedStartLaw K x) :=
  (memLp_finsetSum _ fun i _ ↦ h2 i).const_mul _

omit [MeasurableSpace E] in
theorem normalizedPartialSum_zero (d : E × E → ℝ) (n : ℕ) :
    normalizedPartialSum d n 0 = 0 := by
  funext ω
  simp [normalizedPartialSum]

noncomputable def normalizationWeights : ℕ → ℕ → ℝ := fun n _ ↦ (Real.sqrt (n : ℝ))⁻¹

/-- The normalized edge sums are genuine fixed-start martingales. -/
theorem martingale_normalizedPartialSum (x : E) (d : E × E → ℝ)
    (hd : Measurable d) (h2 : ∀ i, MemLp (edgeValue d i) 2 (fixedStartLaw K x))
    (h0 : ∀ (i : ℕ), ∀ᵐ (ω : ℕ → E) ∂fixedStartLaw K x, (∫ y, d (ω i,y) ∂K (ω i)) = 0) (n : ℕ) :
    Martingale (normalizedPartialSum d n) Filtration.piLE (fixedStartLaw K x) := by
  let A := weightedArray K x d normalizationWeights hd h2 h0
  have hp (j : ℕ) : A.partialSum n j = normalizedPartialSum d n j := by
    funext ω
    change (∑ i ∈ Finset.range j, (Real.sqrt (n : ℝ))⁻¹ * edgeValue d i ω) = _
    exact (Finset.mul_sum ..).symm
  have h := A.martingale_partialSum n
  have hpfun : A.partialSum n = normalizedPartialSum d n := funext hp
  rw [hpfun] at h
  exact h

/-- Every block, including mesh endpoints capped at n, is dominated by the
fixed-start expected total bracket of that row. -/
theorem integral_normalized_block_sq_le_occupation (x : E) (d : E × E → ℝ)
    (hd : Measurable d) (h2 : ∀ i, MemLp (edgeValue d i) 2 (fixedStartLaw K x))
    (h0 : ∀ (i : ℕ), ∀ᵐ (ω : ℕ → E) ∂fixedStartLaw K x, (∫ y, d (ω i,y) ∂K (ω i)) = 0)
    (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (∫ ω, (normalizedPartialSum d n b ω - normalizedPartialSum d n a ω)^2
      ∂fixedStartLaw K x) ≤ occupationAverage K (Measure.dirac x) (edgeBracket K d) n := by
  let A := weightedArray K x d normalizationWeights hd h2 h0
  have hp (j : ℕ) : A.partialSum n j = normalizedPartialSum d n j := by
    funext ω
    change (∑ i ∈ Finset.range j, (Real.sqrt (n : ℝ))⁻¹ * edgeValue d i ω) = _
    exact (Finset.mul_sum ..).symm
  have hv : (∫ ω, A.predVar n ω ∂fixedStartLaw K x) =
      occupationAverage K (Measure.dirac x) (edgeBracket K d) n := by
    have hc (i : ℕ) :
        (fixedStartLaw K x)[fun ω ↦ edgeValue d i ω ^ 2 | Filtration.piLE i] =ᵐ[fixedStartLaw K x]
          fun ω ↦ edgeBracket K d (ω i) :=
      PathKernel.condExp_edge K (Measure.dirac x) i (fun z ↦ d z ^ 2) (hd.pow_const 2)
        ((h2 i).integrable_sq)
    have hi (i : ℕ) : Integrable (fun ω : ℕ → E ↦ edgeBracket K d (ω i)) (fixedStartLaw K x) :=
      integrable_condExp.congr (hc i)
    have hm : Measurable (edgeBracket K d) := (hd.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'.measurable
    rw [← expected_pathAverage_eq_occupation K (Measure.dirac x) (edgeBracket K d) hm hi]
    change (∫ ω, A.predVar n ω ∂fixedStartLaw K x) =
      (∫ ω, pathAverage (edgeBracket K d) n ω ∂fixedStartLaw K x)
    unfold AlphaRAR.MartDiffArray.predVar pathAverage
    rw [integral_finsetSum _ (fun i _ ↦ (show Integrable (A.condVar n i) (fixedStartLaw K x) from integrable_condExp)),
        integral_const_mul, integral_finsetSum _ (fun i _ ↦ hi i)]
    have hs : ((Real.sqrt (n : ℝ))⁻¹)^2 = (n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      _ = ∑ i ∈ Finset.range n, ((Real.sqrt (n : ℝ))⁻¹)^2 *
          ∫ ω, edgeBracket K d (ω i) ∂fixedStartLaw K x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [AlphaRAR.MartDiffArray.condVar, integral_condExp ((A.𝓕 n).le i)]
        change (∫ ω, ((Real.sqrt (n : ℝ))⁻¹ * edgeValue d i ω)^2 ∂fixedStartLaw K x) = _
        simp_rw [mul_pow]
        rw [integral_const_mul, ← integral_congr_ae (hc i), integral_condExp (Filtration.piLE.le i)]
      _ = _ := by rw [hs, Finset.mul_sum]
  have h := integral_block_sq_le_predVar A n a b hab hbn
  simpa only [hp, hv] using h

/-- Convergence of the genuine fixed-start expected bracket supplies one finite
second-moment bound simultaneously for all normalized intervals. -/
theorem normalized_block_bound_of_occupation_convergence (x : E) (d : E × E → ℝ)
    (hd : Measurable d) (h2 : ∀ i, MemLp (edgeValue d i) 2 (fixedStartLaw K x))
    (h0 : ∀ (i : ℕ), ∀ᵐ (ω : ℕ → E) ∂fixedStartLaw K x,
      (∫ y, d (ω i,y) ∂K (ω i)) = 0)
    {v : ℝ} (hconv : Tendsto
      (fun n ↦ occupationAverage K (Measure.dirac x) (edgeBracket K d) n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n a b : ℕ, a ≤ b → b ≤ n →
      (∫ ω, (normalizedPartialSum d n b ω - normalizedPartialSum d n a ω)^2
        ∂fixedStartLaw K x) ≤ C := by
  obtain ⟨C, hC⟩ := hconv.bddAbove_range
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n a b hab hbn
  exact (integral_normalized_block_sq_le_occupation K x d hd h2 h0 n a b hab hbn).trans
    ((hC (Set.mem_range_self n)).trans (le_max_left _ _))

/-- The required block bound holds at almost every original starting state.
Only stationary L² of the edge observable is assumed; the finite bound may
depend on that state, and no uniform bound over starting states is introduced. -/
theorem ae_normalized_block_bound (π : Measure E) [IsProbabilityMeasure π]
    (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π))
    (d : E × E → ℝ) (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z ^ 2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) :
    ∀ᵐ x ∂π, ∃ C : ℝ, 0 < C ∧ ∀ n a b : ℕ, a ≤ b → b ≤ n →
      (∫ ω, (normalizedPartialSum d n b ω - normalizedPartialSum d n a ω)^2
        ∂fixedStartLaw K x) ≤ C := by
  have hmem (i : ℕ) : ∀ᵐ x ∂π, MemLp (edgeValue d i) 2 (fixedStartLaw K x) := by
    have hp : MeasurePreserving (fun ω : ℕ → E ↦ (ω i,ω (i+1))) (pathLaw K π) (π ⊗ₘ K) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)), PathKernel.edge_stationary K π hinv i⟩
    have hi : Integrable (fun ω ↦ edgeValue d i ω ^ 2) (pathLaw K π) :=
      hp.integrable_comp_of_integrable hd2
    filter_upwards [trajectory_integrable_disintegration (historyKernel K) π hi] with x hx
    exact (memLp_two_iff_integrable_sq (hd.comp hp.measurable).aestronglyMeasurable).mpr hx
  have hm : Measurable (edgeBracket K d) :=
    (hd.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hi : Integrable (edgeBracket K d) π := by
    have h := ((Measure.integrable_compProd_iff hd2.aestronglyMeasurable).mp hd2).2
    change Integrable (fun x ↦ ∫ y, d (x,y)^2 ∂K x) π
    simpa only [Real.norm_eq_abs, abs_sq] using h
  have hconv := WeightedClock.ae_occupationAverage_integrable K π hinv herg hm hi
    (fun x ↦ integral_nonneg (fun y ↦ sq_nonneg (d (x,y))))
  filter_upwards [ae_all_iff.mpr hmem, ae_fixedStart_all_times (historyKernel K) π herg hc,
    hconv] with x hx h0 hlim
  exact normalized_block_bound_of_occupation_convergence K x d hd hx
    (fun i ↦ h0.mono (fun _ hω ↦ hω i)) hlim

end QuenchedKV.IntervalMoments
end PartStoppedBracket

section PartSmallJumpUniform
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped ENNReal Topology
namespace QuenchedKV.MartingaleProjections
open ErgodicTheory ScalarBridge
open PathIdentification (observation observation_le)
variable {E : Type*} [MeasurableSpace E]

/-- Uniformly in the time parameter, the polygonal edge martingale and its
left-endpoint step process differ by a negligible jump at almost every start. -/
theorem ae_uniform_polygonal_step_gap (K : Kernel E E) [IsMarkovKernel K]
    (π : Measure E) [IsProbabilityMeasure π] (hinv : K ∘ₘ π = π)
    (herg : Ergodic shift (pathLaw K π)) (d : E × E → ℝ) (hd : Measurable d)
    (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K)) :
    ∀ᵐ x ∂π, ∀ r > (0:ℝ), Tendsto (fun n : ℕ ↦ (fixedStartLaw K x).real
      {ω | ∃ t : Time, r < |polygonalMart d n ω t - stepAt d n ω t|}) atTop (𝓝 0) := by
  filter_upwards [ae_small_jumps K π hinv herg d hd2] with x hx r hr
  let A (n : ℕ) : Set (ℕ → E) := {ω | ∃ i ≤ n, r < |edgeValue d i ω| / Real.sqrt n}
  have hm (n : ℕ) : MeasurableSet (A n) := by
    change MeasurableSet {ω : ℕ → E | ∃ i ≤ n, r < |edgeValue d i ω| / Real.sqrt n}
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i ≤ n
    · simp only [hi,true_and]
      apply measurableSet_lt measurable_const
      unfold edgeValue
      fun_prop
    · simp [hi]
  have hz : Tendsto (fun n ↦ fixedStartLaw K x (A n)) atTop (𝓝 0) := by
    have hv := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (As := A) (μ := fixedStartLaw K x) atTop MeasurableSet.empty hm (by
        filter_upwards [hx] with ω hω
        filter_upwards [hω r hr,eventually_gt_atTop (0:ℕ)] with n hn hn0
        change (∃ i ≤ n, r < |edgeValue d i ω| / Real.sqrt n) ↔ False
        refine iff_false_intro ?_
        rintro ⟨i,hi,hb⟩
        exact hb.not_ge ((div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn0))).mpr (hn i hi)))
    simpa only [measure_empty] using hv
  have hR : Tendsto (fun n ↦ (fixedStartLaw K x).real (A n)) atTop (𝓝 0) := by
    simpa only [Measure.real,ENNReal.toReal_zero,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  apply squeeze_zero (fun n ↦ ENNReal.toReal_nonneg) _ hR
  intro n
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨t,ht⟩
  exact ⟨observation n t,observation_le n t,ht.trans_le (polygonal_step_gap d n ω t)⟩

end QuenchedKV.MartingaleProjections
end PartSmallJumpUniform

section PartMartingaleWIP
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology ENNReal NNReal BigOperators

namespace QuenchedKV

open ErgodicTheory IntervalMoments MartingaleProjections ScalarBridge

private noncomputable def edgePrefix {E : Type*} (d : E × E → ℝ) (n j : ℕ) (ω : ℕ → E) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range j, edgeValue d i ω

private theorem polygonalMart_zero {E : Type*} (d : E × E → ℝ) (n : ℕ) (ω : ℕ → E) :
    polygonalMart d n ω PathIdentification.zeroTime = 0 := by
  change (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n,
    edgeValue d i ω * max 0 (min 1 ((n:ℝ)*0 - i))) = 0
  simp

private theorem stepAt_eq_normalized {E : Type*} (d : E × E → ℝ) (n : ℕ)
    (ω : ℕ → E) (t : Time) :
    stepAt d n ω t = edgePrefix d n (PathIdentification.observation n t) ω := by
  simp only [stepAt, edgePrefix, div_eq_mul_inv, mul_comm]

/-- At a fixed start, terminal Gaussian increment laws, the interval second-moment
estimate and the interpolation error prove tightness of the canonical polygonal martingale. -/
private theorem edge_tight_from_block_estimates {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (d : E × E → ℝ) (hd : Measurable d) (v : ℝ≥0)
    (hM : ∀ n, Martingale (edgePrefix d n) Filtration.piLE (P : Measure (ℕ → E)) ∧
      ∀ j, MemLp (edgePrefix d n j) 2 (P : Measure (ℕ → E)))
    (hbound : ∃ C : ℝ, ∀ n a b, a ≤ b → b ≤ n →
      ∫ ω, (edgePrefix d n b ω - edgePrefix d n a ω)^2 ∂(P : Measure (ℕ → E)) ≤ C)
    (hclose : ∀ r : ℝ, 0 < r → Tendsto
      (fun n ↦ (P : Measure (ℕ → E)).real {ω | ∃ t, r < |polygonalMart d n ω t - stepAt d n ω t|})
      atTop (𝓝 0))
    (hweak : ∀ s t : Time, s ≤ t →
      TendstoInDistribution (fun n ω ↦ stepAt d n ω t - stepAt d n ω s) atTop id
        (fun _ ↦ (P : Measure (ℕ → E))) (gaussianReal 0 ((v:ℝ) * ((t:ℝ)-(s:ℝ))).toNNReal)) :
    IsTightMeasureSet {((p : ProbabilityMeasure Path) : Measure Path) |
      p ∈ Set.range (fun n ↦ P.map (polygonalMart d n))} := by
  apply PathIdentification.martingale_tight_of_terminal_blocks P (polygonalMart d)
    (edgePrefix d) (measurable_polygonalMart hd) (polygonalMart_zero d)
    (fun n ↦ (hM n).1)
  · simpa only [stepAt_eq_normalized] using hclose
  intro r hr
  refine ⟨GaussianTail.blockExcess v r, GaussianTail.total_blockExcess_tendsto v hr, ?_⟩
  intro m j
  let lo := PathIdentification.grid m j
  let hi := PathIdentification.grid m ((j:ℕ)+2)
  have hst : lo ≤ hi := PathIdentification.grid_mono m (Nat.le_add_right _ _)
  let s : ℝ≥0 := ⟨(hi:ℝ)-(lo:ℝ), sub_nonneg.mpr hst⟩
  let Q := gaussianReal 0 (v*s)
  refine ⟨∫ z, max (|z|-r) 0 ∂Q, GaussianTail.block_bound v s m r
    (PathIdentification.grid_width m j), ?_⟩
  have heq : ((v:ℝ)*((hi:ℝ)-(lo:ℝ))).toNNReal = v*s := by
    ext
    change (Real.toNNReal ((v:ℝ)*((hi:ℝ)-(lo:ℝ))) : ℝ) =
      (v:ℝ)*((hi:ℝ)-(lo:ℝ))
    exact Real.coe_toNNReal _ (mul_nonneg v.2 (sub_nonneg.mpr hst))
  have hh := hweak lo hi hst
  rw [heq] at hh
  have hweak' : TendstoInDistribution
      (PathIdentification.blockIncrement (edgePrefix d) m j) atTop id
      (fun _ ↦ (P : Measure (ℕ → E))) Q := by
    change TendstoInDistribution (fun n ω ↦ edgePrefix d n (PathIdentification.observation n hi) ω -
      edgePrefix d n (PathIdentification.observation n lo) ω) atTop id _ _
    simpa only [stepAt_eq_normalized,Q] using hh
  obtain ⟨C,hC⟩ := hbound
  apply PathIdentification.integral_terminal_excess_of_weak_convergence (C := C) hweak'
    (fun n ↦ ((hM n).2 _).sub ((hM n).2 _))
    (memLp_id_gaussianReal (μ := 0) (v := v*s) 2) _ hr.le
  intro n
  apply hC n (PathIdentification.observation n lo) (PathIdentification.observation n hi)
    _ (PathIdentification.observation_le n hi)
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))

private theorem common_edge_wip_of_interval_bound {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π)) (d : E × E → ℝ)
    (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) (v : ℝ≥0)
    (hv : ∫ z, d z^2 ∂(π ⊗ₘ K) = v)
    (hbound : ∀ᵐ x ∂π, ∃ C : ℝ, 0 < C ∧ ∀ n a b : ℕ, a ≤ b → b ≤ n →
      (∫ ω, (edgePrefix d n b ω - edgePrefix d n a ω)^2 ∂fixedStartLaw K x) ≤ C) :
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧
      ∀ᵐ x ∂π, TendstoInDistribution (polygonalMart d) atTop id
        (fun _ ↦ fixedStartLaw K x) (W : Measure Path) := by
  let μ (x : E) : ProbabilityMeasure (ℕ → E) := ⟨fixedStartLaw K x, inferInstance⟩
  let p (x : E) (n : ℕ) := (μ x).map (polygonalMart d n)
  have hdL2 := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mpr hd2
  have hM := Approximation.ae_fixedStart_scaled_martingale_edgeSum K π hinv d hd hdL2 hc
  have hlim : ∀ᵐ x ∂π, ∃ W : ProbabilityMeasure Path,
      (∀ I, W.map (PathIdentification.sample I) = WienerIdentification.finiteLaw v I) ∧
        Tendsto (p x) atTop (𝓝 W) := by
    filter_upwards [hM,hbound,ae_uniform_polygonal_step_gap K π hinv herg d hd hd2,
      ae_segment_clt K π hinv herg d hd hd2 hc,ae_wiener_projections K π hinv herg d hd hd2 hc v hv]
      with x hm hb happ hweak hproj
    obtain ⟨C, _, hC⟩ := hb
    have ht := edge_tight_from_block_estimates (μ x) d hd v hm ⟨C,hC⟩ happ
      (by simpa only [μ,ProbabilityMeasure.coe_mk,hv] using hweak)
    exact WienerIdentification.exists_limit_of_tight_gaussian_projections
      (μ x) (polygonalMart d) (measurable_polygonalMart hd) v ht hproj
  obtain ⟨W,hW,hw⟩ := WienerIdentification.common_scaled_limit π v p hlim
  refine ⟨W,hW,hw.mono fun x hx ↦ ⟨fun n ↦ (measurable_polygonalMart hd n).aemeasurable,
    measurable_id.aemeasurable, ?_⟩⟩
  change Tendsto (p x) atTop (𝓝 (W.map id))
  have hid : W.map id = W := Subtype.ext (by simp)
  rwa [hid]

/-- Quenched functional martingale central limit theorem for the actual Markov-edge
sums with a square-integrable, row-centered increment. A single scaled Wiener law
serves almost every starting point, also when the variance is zero. -/
theorem fixedStart_martingale_WIP {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (π : Measure E) [IsProbabilityMeasure π]
    (hinv : K ∘ₘ π = π) (herg : Ergodic shift (pathLaw K π)) (d : E × E → ℝ)
    (hd : Measurable d) (hd2 : Integrable (fun z ↦ d z^2) (π ⊗ₘ K))
    (hc : ∀ᵐ x ∂π, (∫ y, d (x,y) ∂K x) = 0) (v : ℝ≥0)
    (hv : ∫ z, d z^2 ∂(π ⊗ₘ K) = v) :
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧
      ∀ᵐ x ∂π, TendstoInDistribution (polygonalMart d) atTop id
        (fun _ ↦ fixedStartLaw K x) (W : Measure Path) :=
  common_edge_wip_of_interval_bound K π hinv herg d hd hd2 hc v hv
    (IntervalMoments.ae_normalized_block_bound K π hinv herg d hd hd2 hc)

end QuenchedKV
end PartMartingaleWIP

section PartSpectral
open Filter Finset MeasureTheory
open scoped BigOperators Topology InnerProductSpace

namespace QuenchedKV.Corrector

variable {H G K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The finite potential (I+P+⋯+P^{n-1}) at the observable. -/
noncomputable def potential (P : H →L[ℝ] H) (f : H) (n : ℕ) : H :=
  ∑ i ∈ range n, (P ^ i) f

theorem potential_succ_left (P : H →L[ℝ] H) (f : H) (n : ℕ) :
    potential P f (n+1) = f + P (potential P f n) := by
  rw [potential, Finset.sum_range_succ', potential, map_sum]
  simp [pow_succ', add_comm]

theorem potential_succ_right (P : H →L[ℝ] H) (f : H) (n : ℕ) :
    potential P f (n+1) = potential P f n + (P ^ n) f := by
  simp [potential, sum_range_succ]

theorem potential_sub_image (P : H →L[ℝ] H) (f : H) (n : ℕ) :
    potential P f n - P (potential P f n) = f - (P ^ n) f := by
  have h := (potential_succ_right P f n).symm.trans (potential_succ_left P f n)
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)

/-- The quantity on the left is the unnormalised stationary variance when
`Y i` is the centered observation at time `i` in the Hilbert space of random variables. -/
theorem stationary_variance_identity (P : H →L[ℝ] H) (f : H) (Y : ℕ → K)
    (hc : ∀ i k, ⟪Y i, Y (i+k)⟫_ℝ = ⟪f, (P^k) f⟫_ℝ) (n : ℕ) :
    ‖∑ i ∈ range n, Y i‖ ^ 2 =
      ‖potential P f n‖ ^ 2 +
      ∑ i ∈ range n, (‖potential P f i‖ ^ 2 - ‖P (potential P f i)‖ ^ 2) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    have hn : ‖Y n‖^2 = ‖f‖^2 := by
      simpa [real_inner_self_eq_norm_sq] using hc n 0
    have hcross : ⟪∑ i ∈ range n, Y i, Y n⟫_ℝ = ⟪f, P (potential P f n)⟫_ℝ := by
      rw [sum_inner, potential, map_sum, inner_sum]
      calc
        ∑ i ∈ range n, ⟪Y i, Y n⟫_ℝ =
            ∑ i ∈ range n, ⟪f, (P ^ ((n - 1 - i)+1)) f⟫_ℝ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hni := mem_range.mp hi
          have hir : i+((n-1-i)+1)=n := by omega
          simpa only [hir] using hc i ((n-1-i)+1)
        _ = ∑ i ∈ range n, ⟪f, (P ^ (i+1)) f⟫_ℝ :=
          sum_range_reflect (fun k ↦ ⟪f, (P^(k+1)) f⟫_ℝ) n
        _ = _ := by simp [pow_succ']
    rw [Finset.sum_range_succ, norm_add_sq_real, hcross, hn, ih,
      potential_succ_left, norm_add_sq_real, Finset.sum_range_succ]
    ring

/-- Riesz representation on the closed gradient space. The bound is on a genuine
linear functional on the original state space and is measured by the gradient. -/
theorem riesz_on_gradient_closure [CompleteSpace G] (D : H →ₗ[ℝ] G)
    (L : H →ₗ[ℝ] ℝ) (C : ℝ) (hC : ∀ v, ‖L v‖ ≤ C * ‖D v‖) :
    ∃ g ∈ D.range.topologicalClosure, ∀ v, ⟪g,D v⟫_ℝ = L v := by
  let V := D.range.topologicalClosure
  let e : H →ₗ[ℝ] V := D.codRestrict V fun v ↦
    D.range.le_topologicalClosure (LinearMap.mem_range_self D v)
  have hed : DenseRange e := by
    intro z
    apply closure_subtype.mpr
    have he : Subtype.val '' Set.range e = (D.range : Set G) := by
      ext y
      constructor
      · rintro ⟨_, ⟨v,rfl⟩,rfl⟩
        exact ⟨v,rfl⟩
      · rintro ⟨v,rfl⟩
        exact ⟨e v,⟨v,rfl⟩,rfl⟩
    rw [he]
    exact z.property
  let φ : V →L[ℝ] ℝ := L.extendOfNorm e
  let g : V := (InnerProductSpace.toDual ℝ V).symm φ
  refine ⟨g, g.property, ?_⟩
  intro v
  change ⟪g, e v⟫_ℝ = L v
  rw [show ⟪g, e v⟫_ℝ = φ (e v) from InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq hed ⟨C,hC⟩ v

private lemma contraction_power (P : H →L[ℝ] H)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖) (u : H) (n : ℕ) : ‖(P^n) u‖ ≤ ‖u‖ := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ'] using (hp ((P^n) u)).trans ih

private lemma gradient_norm_square (P : H →L[ℝ] H) (D : H →ₗ[ℝ] G)
    (hD : ∀ u v, ⟪D u, D v⟫_ℝ = 2 * ⟪u - P u, v⟫_ℝ) (u : H) :
    ‖D u‖^2 = ‖u‖^2 - ‖P u‖^2 + ‖u - P u‖^2 := by
  have h := hD u u
  rw [real_inner_self_eq_norm_sq, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm u (P u)] at h
  rw [norm_sub_sq_real]
  linarith


/-- A bound for the sum of the gradient energies of all finite potentials. -/
theorem potential_bounds (P : H →L[ℝ] H) (f : H) (Y : ℕ → K) (D : H →ₗ[ℝ] G)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hc : ∀ i k, ⟪Y i, Y (i+k)⟫_ℝ = ⟪f, (P^k) f⟫_ℝ)
    (hD : ∀ u v, ⟪D u, D v⟫_ℝ = 2 * ⟪u - P u, v⟫_ℝ) (n : ℕ) :
    ‖potential P f n‖^2 ≤ ‖∑ i ∈ range n, Y i‖^2 ∧
    ∑ i ∈ range n, ‖D (potential P f i)‖^2 ≤
      ‖∑ i ∈ range n, Y i‖^2 + (n : ℝ) * (2 * ‖f‖)^2 := by
  have hvar := stationary_variance_identity P f Y hc n
  have hdiss (u : H) : 0 ≤ ‖u‖^2 - ‖P u‖^2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hp u))
  constructor
  · linarith [Finset.sum_nonneg (s := range n) (fun i _ ↦ hdiss (potential P f i))]
  · have hb (i : ℕ) : ‖potential P f i - P (potential P f i)‖^2 ≤ (2 * ‖f‖)^2 := by
      rw [potential_sub_image]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      exact (norm_sub_le _ _).trans (by linarith [contraction_power P hp f i])
    have hs := Finset.sum_le_sum (s := range n) fun i _ ↦ hb i
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    simp_rw [gradient_norm_square P D hD]
    rw [Finset.sum_add_distrib]
    nlinarith [sq_nonneg ‖potential P f n‖]

noncomputable def meanPotential (P : H →L[ℝ] H) (f : H) (n : ℕ) : H :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, potential P f i

theorem meanPotential_sub_image (P : H →L[ℝ] H) (f : H) {n : ℕ} (hn : n ≠ 0) :
    meanPotential P f n - P (meanPotential P f n) = f - (n : ℝ)⁻¹ • potential P f n := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [meanPotential, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    potential_sub_image]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hnr, one_smul, potential]

omit [InnerProductSpace ℝ G] in
private lemma norm_sum_sq_le (v : ℕ → G) (n : ℕ) :
    ‖∑ i ∈ range n, v i‖^2 ≤ (n : ℝ) * ∑ i ∈ range n, ‖v i‖^2 := by
  apply ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sum_le _ _)).trans
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun _ ↦ (1:ℝ)) (fun i ↦ ‖v i‖))

/-- The finite potentials have bounded averaged gradient norm, and their mean
defect tends strongly to the observable. -/
theorem meanPotential_estimates (P : H →L[ℝ] H) (f : H) (Y : ℕ → K) (D : H →ₗ[ℝ] G)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hc : ∀ i k, ⟪Y i, Y (i+k)⟫_ℝ = ⟪f, (P^k) f⟫_ℝ)
    (hD : ∀ u v, ⟪D u, D v⟫_ℝ = 2 * ⟪u - P u, v⟫_ℝ)
    {M : ℝ} (hvar : ∀ n : ℕ, ‖∑ i ∈ range n, Y i‖^2 ≤ n * M) :
    (∀ n, ‖D (meanPotential P f n)‖ ≤ Real.sqrt (M + (2 * ‖f‖)^2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • potential P f n) atTop (𝓝 0) := by
  constructor
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [meanPotential, Real.sqrt_nonneg]
    have hnr : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have h := (potential_bounds P f Y D hp hc hD n).2.trans
      (add_le_add_left (hvar n) _)
    have hs := (norm_sum_sq_le (fun i ↦ D (potential P f i)) n).trans
      (mul_le_mul_of_nonneg_left h (le_of_lt hnr))
    apply Real.le_sqrt_of_sq_le
    rw [meanPotential, map_smul, map_sum, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hnr.le), mul_pow, inv_pow, ← div_eq_inv_mul]
    apply (div_le_iff₀ (sq_pos_of_pos hnr)).mpr
    linarith only [hs]
  · have t : Tendsto (fun n : ℕ ↦ M / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ts : Tendsto (fun n : ℕ ↦ Real.sqrt (M / n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using t.sqrt
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ ts
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    apply Real.le_sqrt_of_sq_le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnr.le), mul_pow, inv_pow,
      ← div_eq_inv_mul]
    apply (div_le_iff₀ (sq_pos_of_pos hnr)).mpr
    calc
      ‖potential P f n‖^2 ≤ (n:ℝ) * M :=
        (potential_bounds P f Y D hp hc hD n).1.trans (hvar n)
      _ = M / n * (n:ℝ)^2 := by field_simp


private theorem inner_limit_on_closure (D : H →ₗ[ℝ] G) (z : ℕ → G) (g : G)
    (C : ℝ) (hC : 0 ≤ C) (hz : ∀ n, ‖z n‖ ≤ C)
    (htest : ∀ v, Tendsto (fun n ↦ ⟪z n,D v⟫_ℝ) atTop (𝓝 ⟪g,D v⟫_ℝ))
    {y : G} (hy : y ∈ D.range.topologicalClosure) :
    Tendsto (fun n ↦ ⟪z n,y⟫_ℝ) atTop (𝓝 ⟪g,y⟫_ℝ) := by
  have hLip (n : ℕ) : LipschitzWith ⟨C,hC⟩ (fun x ↦ ⟪z n,x⟫_ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    rw [Real.dist_eq, dist_eq_norm]
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hz n) (norm_nonneg _))
  have hEq := (LipschitzWith.uniformEquicontinuous _ ⟨C,hC⟩ hLip).equicontinuous
  have hclosed := hEq.isClosed_setOfPred_tendsto (l := atTop)
    (f := fun x ↦ ⟪g,x⟫_ℝ) ((innerSL ℝ g).continuous)
  apply closure_minimal _ hclosed hy
  rintro _ ⟨v,rfl⟩
  exact htest v

private theorem norm_variance_formula (P : H →L[ℝ] H) (f : H) (Y : ℕ → K)
    (hc : ∀ i k, ⟪Y i, Y (i+k)⟫_ℝ = ⟪f, (P^k) f⟫_ℝ) (n : ℕ) :
    ‖∑ i ∈ range n, Y i‖^2 =
      2 * ⟪f,(∑ k ∈ range n, potential P f k) + potential P f n⟫_ℝ - n * ‖f‖^2 := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    have hv := stationary_variance_identity P f Y hc n
    have hvs := stationary_variance_identity P f Y hc (n+1)
    rw [potential_succ_left, norm_add_sq_real] at hvs
    rw [show (∑ i ∈ range (n+1), (‖potential P f i‖^2 - ‖P (potential P f i)‖^2)) =
      (∑ i ∈ range n, (‖potential P f i‖^2 - ‖P (potential P f i)‖^2)) +
        (‖potential P f n‖^2 - ‖P (potential P f n)‖^2) from Finset.sum_range_succ ..] at hvs
    rw [Finset.sum_range_succ (fun k ↦ potential P f k), potential_succ_left,
      Nat.cast_succ]
    simp only [inner_add_right, real_inner_self_eq_norm_sq] at ih ⊢
    linarith

/-- A finite variance limit gives a corrector in the closed gradient space
with the precise required energy. The covariance assumption is the ordinary
stationary two-time inner product, and the gradient identity is the reversible
Dirichlet identity. There are no assumptions about the spectral measure at −1. -/
theorem corrector_of_variance_limit [CompleteSpace G]
    (P : H →L[ℝ] H) (f : H) (Y : ℕ → K) (D : H →ₗ[ℝ] G)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hc : ∀ i k, ⟪Y i, Y (i+k)⟫_ℝ = ⟪f, (P^k) f⟫_ℝ)
    (hD : ∀ u v, ⟪D u, D v⟫_ℝ = 2 * ⟪u-P u,v⟫_ℝ)
    {variance : ℝ} (hvar : Tendsto
      (fun n : ℕ ↦ ‖∑ i ∈ range n, Y i‖^2 / n) atTop (𝓝 variance)) :
    ∃ g ∈ D.range.topologicalClosure,
      (∀ v, ⟪g,D v⟫_ℝ = 2 * ⟪f,v⟫_ℝ) ∧ ‖g‖^2 - ‖f‖^2 = variance := by
  obtain ⟨M,hM⟩ := hvar.bddAbove_range
  have hbound (n : ℕ) : ‖∑ i ∈ range n, Y i‖^2 ≤ n * M := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hnr : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have h := hM (Set.mem_range_self n)
      simpa only [mul_comm M] using (div_le_iff₀ hnr).mp h
  obtain ⟨hz,hr⟩ := meanPotential_estimates P f Y D hp hc hD hbound
  let C := Real.sqrt (M + (2 * ‖f‖)^2)
  let U := meanPotential P f
  let r : ℕ → H := fun n ↦ (n : ℝ)⁻¹ • potential P f n
  have hA : Tendsto (fun n ↦ U n-P (U n)) atTop (𝓝 f) := by
    have h : Tendsto (fun n ↦ f-r n) atTop (𝓝 f) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := f)).sub hr
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (meanPotential_sub_image P f (ne_of_gt hn)).symm
  have htest (v : H) : Tendsto (fun n ↦ ⟪D (U n), D v⟫_ℝ) atTop (𝓝 (2 * ⟪f,v⟫_ℝ)) := by
    simpa only [hD] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (hA.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
  let L : H →ₗ[ℝ] ℝ := (2:ℝ) • innerₗ H f
  have hdual (v : H) : ‖L v‖ ≤ C * ‖D v‖ := by
    apply le_of_tendsto (htest v).norm
    filter_upwards with n
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hz n) (norm_nonneg _))
  obtain ⟨g,hg,hgTest⟩ := riesz_on_gradient_closure D L C hdual
  have hpair (v : H) : ⟪g,D v⟫_ℝ = 2 * ⟪f,v⟫_ℝ := hgTest v
  have hweak := inner_limit_on_closure D (fun n ↦ D (U n)) g C (Real.sqrt_nonneg _) hz
    (fun v ↦ (hpair v).symm ▸ htest v) hg
  have hU : Tendsto (fun n ↦ 2 * ⟪f,U n⟫_ℝ) atTop (𝓝 (‖g‖^2)) := by
    conv at hweak => enter [1,n]; rw [real_inner_comm g (D (U n)), hpair]
    simpa only [real_inner_self_eq_norm_sq] using hweak
  have hr' : Tendsto (fun n ↦ 2 * ⟪f,r n⟫_ℝ) atTop (𝓝 0) := by
    simpa only [inner_zero_right, mul_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) hr)
  have hv' : Tendsto (fun n : ℕ ↦ ‖∑ i ∈ range n, Y i‖^2 / n) atTop
      (𝓝 (‖g‖^2 - ‖f‖^2)) := by
    have h := (hU.add hr').sub (tendsto_const_nhds (x := ‖f‖^2))
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    rw [norm_variance_formula P f Y hc, inner_add_right]
    dsimp only [U, r, meanPotential]
    rw [real_inner_smul_right, real_inner_smul_right]
    field_simp
  exact ⟨g,hg,hpair,tendsto_nhds_unique hv' hvar⟩

end QuenchedKV.Corrector
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace ENNReal

namespace QuenchedKV.Corrector
open KernelOperator
variable {S : Type*} [MeasurableSpace S]
variable (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]

/-- Gradients of globally bounded measurable representatives are a core for the edge corrector. -/
theorem bounded_gradient_core (hπ : P ∘ₘ π = π) {g : EdgeL2 P π}
    (hg : g ∈ (grad P π hπ).toLinearMap.range.topologicalClosure) :
    ∃ (v : ℕ → S → ℝ) (G : ℕ → EdgeL2 P π),
      (∀ l, Measurable (v l)) ∧ (∀ l, ∃ C, ∀ x, |v l x| ≤ C) ∧
      (∀ l, (G l : S × S → ℝ) =ᵐ[π ⊗ₘ P] fun z ↦ v l z.2 - v l z.1) ∧
      Tendsto G atTop (𝓝 g) := by
  let raw : Lp.simpleFunc ℝ 2 π → EdgeL2 P π := fun u ↦ grad P π hπ u.val
  have hsub : Set.range (grad P π hπ) ⊆ closure (Set.range raw) := by
    rintro _ ⟨v,rfl⟩
    exact map_mem_closure (grad P π hπ).continuous ((Lp.simpleFunc.denseRange (by norm_num)) v)
      (by rintro u ⟨w,rfl⟩; exact Set.mem_range_self w)
  change g ∈ closure (Set.range (grad P π hπ)) at hg
  obtain ⟨G,hG,hlim⟩ := mem_closure_iff_seq_limit.mp (closure_minimal hsub isClosed_closure hg)
  choose u hu using hG
  refine ⟨fun l ↦ (Lp.simpleFunc.toSimpleFunc (u l)), G, fun l ↦ Lp.simpleFunc.measurable (u l),
    fun l ↦ (Lp.simpleFunc.toSimpleFunc (u l)).exists_forall_norm_le, ?_, hlim⟩
  intro l
  rw [← hu l]
  have he := (Lp.simpleFunc.toSimpleFunc_eq_toFun (u l)).symm
  exact (gradient_ae P π hπ (u l).val).trans <|
    ((second_preserves P π hπ).quasiMeasurePreserving.ae_eq_comp he).sub
    ((first_preserves P π).quasiMeasurePreserving.ae_eq_comp he)

/-- Globally antisymmetric measurable representative. It vanishes on every diagonal edge,
including the holding edges inserted by a time change. -/
noncomputable def antisymmetricVersion (g : EdgeL2 P π) (z : S × S) : ℝ :=
  (g z - g (Prod.swap z)) / 2

omit [IsMarkovKernel P] [IsProbabilityMeasure π] in
theorem antisymmetricVersion_properties (g : EdgeL2 P π)
    (ha : ∀ᵐ z ∂π ⊗ₘ P, g (Prod.swap z) = -g z) :
    Measurable (antisymmetricVersion P π g) ∧
    (∀ z, antisymmetricVersion P π g (Prod.swap z) = -antisymmetricVersion P π g z) ∧
    (∀ x, antisymmetricVersion P π g (x,x) = 0) ∧
    (antisymmetricVersion P π g =ᵐ[π ⊗ₘ P] (g : S × S → ℝ)) := by
  refine ⟨((Lp.stronglyMeasurable g).measurable.sub
    ((Lp.stronglyMeasurable g).measurable.comp measurable_swap)).div_const _, ?_, ?_, ?_⟩
  · intro z
    simp only [antisymmetricVersion, Prod.swap_swap]
    ring
  · intro x
    simp [antisymmetricVersion]
  · filter_upwards [ha] with z hz
    simp only [antisymmetricVersion, hz]
    ring

omit [MeasurableSpace S] in
theorem integral_sq_of_L2 {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (X : Lp ℝ 2 μ) {u : T → ℝ} (hu : (X : T → ℝ) =ᵐ[μ] u) :
    ∫ z, (u z)^2 ∂μ = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  simp [hz,pow_two]

/-- Adding the state observable to the chosen everywhere-defined current produces the
martingale increments at the level of measurable edge representatives. -/
theorem centered_field_version (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    {g : EdgeL2 P π} {u : StateL2 π} {f : S → ℝ} (hu : (u : S → ℝ) =ᵐ[π] f)
    (hg : g ∈ (grad P π hπ).toLinearMap.range.topologicalClosure)
    (hp : ∀ v, ⟪g, grad P π hπ v⟫_ℝ = 2 * ⟪u, v⟫_ℝ) :
    let b := antisymmetricVersion P π g
    let d : S × S → ℝ := fun z ↦ b z + f z.1
    (∀ z, b (Prod.swap z) = -b z) ∧ (∀ x, b (x,x) = 0) ∧
    Measurable b ∧ (b =ᵐ[π ⊗ₘ P] (g : S × S → ℝ)) ∧
    MemLp d 2 (π ⊗ₘ P) ∧ (∀ᵐ x ∂π, ∫ y, d (x,y) ∂P x = 0) ∧
    ∫ z, (d z)^2 ∂(π ⊗ₘ P) = ‖g‖^2 - ‖u‖^2 := by
  obtain ⟨ha,_,hr,hn⟩ := centered_corrector P π hπ hs hg hp
  obtain ⟨hm,has,hd,hb⟩ := antisymmetricVersion_properties P π g ha
  dsimp only
  let D := g + firstPull P π u
  have hD : (D : S × S → ℝ) =ᵐ[π ⊗ₘ P] fun z ↦ antisymmetricVersion P π g z + f z.1 :=
    (Lp.coeFn_add _ _).trans (hb.symm.add ((Lp.coeFn_compMeasurePreserving u
      (first_preserves P π)).trans ((first_preserves P π).quasiMeasurePreserving.ae_eq_comp hu)))
  refine ⟨has,hd,hm,hb,MemLp.ae_eq hD (Lp.memLp D), ?_, (integral_sq_of_L2 D hD).trans hn⟩
  have hrow := conditionalRow_ae P π D
  change conditionalRow P π D = 0 at hr
  rw [hr] at hrow
  have hzero := hrow.symm.trans (Lp.coeFn_zero ℝ 2 π)
  filter_upwards [hzero,Measure.ae_ae_of_ae_compProd hD] with x hx h
  exact (integral_congr_ae h).symm.trans hx

end QuenchedKV.Corrector
open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace ENNReal

namespace QuenchedKV.Corrector
open KernelOperator
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable {L : Measure Ω} {π : Measure S} {X : ℕ → Ω → S}

/-- The canonical Hilbert-space observation, using the prescribed marginal of each coordinate. -/
noncomputable def observation (hX : ∀ i, MeasurePreserving (X i) L π) (f : Lp ℝ 2 π) (i : ℕ) :
    Lp ℝ 2 L := Lp.compMeasurePreserving (X i) (hX i) f

lemma observation_ae (hX : ∀ i, MeasurePreserving (X i) L π) (u : Lp ℝ 2 π)
    {f : S → ℝ} (hu : (u : S → ℝ) =ᵐ[π] f) (i : ℕ) :
    (observation hX u i : Ω → ℝ) =ᵐ[L] fun ω ↦ f (X i ω) :=
  (Lp.coeFn_compMeasurePreserving u (hX i)).trans ((hX i).quasiMeasurePreserving.ae_eq_comp hu)

lemma observation_lag (hX : ∀ i, MeasurePreserving (X i) L π) (u : Lp ℝ 2 π) (i j : ℕ) :
    ⟪observation hX u i, observation hX u j⟫_ℝ = ∫ ω, u (X i ω) * u (X j ω) ∂L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [observation_ae hX u .rfl i,observation_ae hX u .rfl j] with ω hi hj
  simp [hi,hj, mul_comm]

/-- The ordinary variance of a centered finite coordinate sum is exactly the
squared Hilbert-space norm of the sum of the L² coordinate pullbacks. -/
theorem variance_observation_sum [IsProbabilityMeasure L] [IsProbabilityMeasure π]
    (hX : ∀ i, MeasurePreserving (X i) L π) (f : S → ℝ) (hm : Measurable f)
    (hf : MemLp f 2 π) (hc : ∫ x, f x ∂π = 0) (n : ℕ) :
    variance (fun ω ↦ ∑ i ∈ range n, f (X i ω)) L = ‖∑ i ∈ range n, observation hX (hf.toLp f) i‖^2 := by
  let u := hf.toLp f
  have hu : (u : S → ℝ) =ᵐ[π] f := hf.coeFn_toLp
  have hi (i : ℕ) : Integrable (fun ω ↦ f (X i ω)) L :=
    (hX i).integrable_comp_of_integrable (hf.integrable (by norm_num))
  have hmean (i : ℕ) : ∫ ω, f (X i ω) ∂L = 0 := by
    rw [← integral_map (hX i).measurable.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable,
      (hX i).map_eq, hc]
  have hs : Measurable (fun ω ↦ ∑ i ∈ range n, f (X i ω)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hm.comp (hX i).measurable
  rw [variance_of_integral_eq_zero hs.aemeasurable
    (by rw [integral_finsetSum _ fun i _ ↦ hi i]; simp [hmean])]
  apply integral_sq_of_L2
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  filter_upwards [ae_all_iff.mpr (observation_ae hX u hu)] with ω hω
  exact Finset.sum_congr rfl fun i _ ↦ hω i

/-- The current, its bounded-gradient approximation, and its centered edge martingale,
all expressed on the underlying measurable state space. -/
structure EdgeCurrent (P : Kernel S S) (π : Measure S) (f : S → ℝ) (variance : ℝ) where
  field : S × S → ℝ
  measurable_field : Measurable field
  memLp_field : MemLp field 2 (π ⊗ₘ P)
  antisymmetric : ∀ z, field (Prod.swap z) = -field z
  diagonal : ∀ x, field (x,x) = 0
  potential : ℕ → S → ℝ
  measurable_potential : ∀ l, Measurable (potential l)
  bounded_potential : ∀ l, ∃ C, ∀ x, |potential l x| ≤ C
  error_tendsto : Tendsto (fun l ↦ ∫ z, (field z - (potential l z.2 - potential l z.1))^2 ∂(π ⊗ₘ P))
    atTop (𝓝 0)
  memLp_increment : MemLp (fun z ↦ field z + f z.1) 2 (π ⊗ₘ P)
  row_increment : ∀ᵐ x ∂π, ∫ y, (field (x,y) + f x) ∂P x = 0
  increment_sq : ∫ z, (field z + f z.1)^2 ∂(π ⊗ₘ P) = variance

/-- Construction of a measurable current and bounded measurable potentials for a reversible
kernel from its stationary covariance and the limit of ordinary finite-sum variances. -/
theorem edge_current_of_stationary_covariance [IsProbabilityMeasure L] [IsProbabilityMeasure π]
    (P : Kernel S S) [IsMarkovKernel P] (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (hX : ∀ i, MeasurePreserving (X i) L π) (f : S → ℝ) (hm : Measurable f)
    (hf : MemLp f 2 π) (hc : ∫ x, f x ∂π = 0)
    (hlag : ∀ i k, ∫ ω, (hf.toLp f) (X i ω) * (hf.toLp f) (X (i+k) ω) ∂L =
      ⟪hf.toLp f, ((markov P π hπ)^k) (hf.toLp f)⟫_ℝ)
    {variance : ℝ} (hv : Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance
      (fun ω ↦ ∑ i ∈ range n, f (X i ω)) L / n) atTop (𝓝 variance)) :
    Nonempty (EdgeCurrent P π f variance) := by
  let U := hf.toLp f
  let M := markov P π hπ
  let D := grad P π hπ
  have hxy (i k : ℕ) : ⟪observation hX U i, observation hX U (i+k)⟫_ℝ = ⟪U, (M^k) U⟫_ℝ :=
    (observation_lag hX U i (i+k)).trans (hlag i k)
  have hv' : Tendsto (fun n : ℕ ↦ ‖∑ i ∈ range n, observation hX U i‖^2 / n) atTop (𝓝 variance) := by
    simpa only [variance_observation_sum hX f hm hf hc, U] using hv
  obtain ⟨g,hg,hpair,hgv⟩ := corrector_of_variance_limit M U (observation hX U)
    D.toLinearMap (contraction P π hπ) hxy (gradient_pairing P π hπ hs) hv'
  obtain ⟨v,G,hvm,hvb,hG,hlimit⟩ := bounded_gradient_core P π hπ hg
  obtain ⟨has,hd,hgm,hbg,hdLp,hr,hn⟩ := centered_field_version P π hπ hs hf.coeFn_toLp hg hpair
  let b := antisymmetricVersion P π g
  have err (l : ℕ) : ∫ z, (b z - (v l z.2 - v l z.1))^2 ∂(π ⊗ₘ P) = ‖g-G l‖^2 :=
    integral_sq_of_L2 _ ((Lp.coeFn_sub g (G l)).trans (hbg.symm.sub (hG l)))
  have hlim : Tendsto (fun l ↦ ‖g-G l‖^2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := g)).sub hlimit).norm.pow 2)
  exact ⟨⟨b,hgm,MemLp.ae_eq hbg.symm (Lp.memLp g),has,hd,v,hvm,hvb,
    (by simpa only [err] using hlim),hdLp,hr,hn.trans hgv⟩⟩

end QuenchedKV.Corrector
open Filter Finset MeasureTheory ProbabilityTheory FixedStartKVTarget
open scoped BigOperators Topology InnerProductSpace ENNReal

namespace QuenchedKV.Corrector
open KernelOperator

/-- A reversible kernel with a finite ordinary stationary asymptotic variance has
an exact square-integrable edge martingale and a globally antisymmetric gradient-limit
correction. The summands may start at any deterministic offset, including zero or one. -/
theorem stationary_edge_current {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (f : S → ℝ) (hm : Measurable f) (hf : MemLp f 2 π) (hc : ∫ x, f x ∂π = 0)
    (offset : ℕ) {variance : ℝ} (hv : Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance
      (fun ω : ℕ → S ↦ ∑ i ∈ range n, f (ω (i+offset))) (pathLaw P π) / n) atTop (𝓝 variance)) :
    Nonempty (EdgeCurrent P π f variance) := by
  apply edge_current_of_stationary_covariance P hπ hs
    (fun i ↦ PathKernel.coord_preserves P π hπ (i+offset)) f hm hf hc _ hv
  intro i k
  simpa only [Nat.add_right_comm i k offset] using
    PathKernel.lag_inner P π hπ (hf.toLp f) (hf.toLp f) (i+offset) k

/-- An exact finite-path identity for every state sequence and every horizon. -/
theorem EdgeCurrent.sum_decomposition {S : Type*} [MeasurableSpace S] {P : Kernel S S}
    {π : Measure S} {f : S → ℝ} {v : ℝ} (c : EdgeCurrent P π f v) (ω : ℕ → S) (n : ℕ) :
    ∑ i ∈ range n, f (ω i) = (∑ i ∈ range n, (c.field (ω i,ω (i+1)) + f (ω i))) -
      ∑ i ∈ range n, c.field (ω i,ω (i+1)) := by
  rw [Finset.sum_add_distrib]
  abel

/-- The stationary finite-variance corrector has the variational H-minus-one energy,
including the exact value of the supremum. -/
theorem corrector_hminus_one {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (D : H →ₗ[ℝ] G) {u : H} {g : G}
    (hg : g ∈ D.range.topologicalClosure)
    (hpair : ∀ v, ⟪g, D v⟫_ℝ = 2 * ⟪u, v⟫_ℝ) :
    IsLUB (Set.range fun v ↦ 2 * ⟪u, v⟫_ℝ - ‖D v‖^2 / 2) (‖g‖^2 / 2) := by
  have formula (v : H) : 2 * ⟪u,v⟫_ℝ - ‖D v‖^2/2 = ‖g‖^2/2 - ‖g-D v‖^2/2 := by
    rw [norm_sub_sq_real, hpair]
    ring
  constructor
  · rintro x ⟨v,rfl⟩
    change 2 * ⟪u,v⟫_ℝ - ‖D v‖^2/2 ≤ ‖g‖^2/2
    rw [formula]
    nlinarith [sq_nonneg ‖g-D v‖]
  · intro C hC
    change g ∈ closure (Set.range D) at hg
    obtain ⟨s,his,hlim⟩ := mem_closure_iff_seq_limit.mp hg
    have hzero : Tendsto (fun n ↦ ‖g-s n‖^2 / 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := g)).sub hlim).norm.pow 2).div_const 2
    have hL : Tendsto (fun n ↦ ‖g‖^2 / 2 - ‖g-s n‖^2 / 2) atTop (𝓝 (‖g‖^2/2)) := by
      simpa using (tendsto_const_nhds (x := ‖g‖^2/2)).sub hzero
    apply le_of_tendsto hL
    filter_upwards with n
    obtain ⟨v,hv⟩ := his n
    exact hv ▸ (formula v ▸ hC (Set.mem_range_self v))

end QuenchedKV.Corrector
end PartSpectral

section PartClosure
open Filter Finset MeasureTheory ProbabilityTheory FixedStartKVTarget
open scoped BigOperators Topology ENNReal

namespace QuenchedKV.Closure

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Every horizon lies between consecutive powers of two. Crossing the threshold
at n entails crossing half that standardized threshold at the greater dyadic horizon. -/
theorem dyadic_crossing_to_all (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℕ → ℝ)
    (h : ∀ ε > (0 : ℝ), Tendsto (fun j : ℕ ↦ μ.real (Clock.crosses F (2^j)
      (ε * Real.sqrt ((2^j : ℕ) : ℝ)))) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ μ.real (Clock.crosses F n (ε * Real.sqrt n)))
      atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall (fun _ ↦ hb.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro η hη
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_order.1 (h (ε/2) (by positivity))).2 η hη)
  filter_upwards [eventually_ge_atTop (2^J : ℕ)] with n hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : (0:ℕ)<2) _) hn).ne'
  let j := Nat.log 2 n + 1
  have hJj : J ≤ j := (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have hnle : n ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hjn : 2^j ≤ 4*n := by
    have hlog := Nat.pow_log_le_self 2 hn0
    dsimp only [j]
    rw [pow_succ]
    omega
  have hjnr : ((2^j : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hjn
  have hs := Real.sqrt_le_sqrt hjnr
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hs
  have hscale : (ε/2) * Real.sqrt ((2^j : ℕ) : ℝ) ≤ ε * Real.sqrt n := by
    nlinarith [mul_le_mul_of_nonneg_left hs hε.le]
  apply lt_of_le_of_lt _ (hJ j hJj)
  apply measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨k,hk,ha⟩
  exact ⟨k,hk.trans hnle,hscale.trans_lt ha⟩

/-- The residual of approximation l is an actual everywhere-defined edge function. -/
def residual (g : S × S → ℝ) (v : ℕ → S → ℝ) (l : ℕ) (z : S × S) : ℝ :=
  g z - (v l z.2 - v l z.1)

/-- Extended nonnegative versions permit arbitrary null rows. -/
noncomputable def rowEnergy (P : Kernel S S) (a : S × S → ℝ) (x : S) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((a (x,y))^2) ∂P x

lemma rowEnergy_measurable (P : Kernel S S) [IsSFiniteKernel P] {a : S × S → ℝ} (ha : Measurable a) :
    Measurable (rowEnergy P a) :=
  (ENNReal.measurable_ofReal.comp (ha.pow_const 2)).lintegral_kernel_prod_right'

lemma rowEnergy_lintegral (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    {a : S × S → ℝ} (ha : Measurable a) (h2 : MemLp a 2 (π ⊗ₘ P)) :
    ∫⁻ x, rowEnergy P a x ∂π = ENNReal.ofReal (∫ z, (a z)^2 ∂(π ⊗ₘ P)) := by
  change (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((a (x,y))^2) ∂P x ∂π) = _
  rw [← Measure.lintegral_compProd (μ := π) (κ := P) (f := fun z ↦ ENNReal.ofReal ((a z)^2))
    (ENNReal.measurable_ofReal.comp (ha.pow_const 2))]
  exact (ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (.of_forall fun z ↦ sq_nonneg _)).symm

/-- The normalized real occupation used in a fixed-start dyadic maximal inequality. -/
noncomputable def normalizedOccupation (P : Kernel S S) (e : S → ℝ≥0∞) (n : ℕ) (x : S) : ℝ :=
  (WeightedClock.occupation P e n x).toReal / n

/-- A pointwise occupation bound controls its normalized real form, for every nonzero horizon. -/
private lemma occupation_real_le (P : Kernel S S) {e : S → ℝ≥0∞} {x : S}
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (h : WeightedClock.occupation P e n x ≤ (n : ℝ≥0∞) * ENNReal.ofReal c) :
    normalizedOccupation P e n x ≤ c := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ hnr).2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc, mul_comm c] using hr

/-- Dyadic estimates for the residual currents, with their true expected local
energies on the right, pass to the full closed-gradient current for almost every start. -/
theorem closure_from_occupation (P : Kernel S S) [IsMarkovKernel P] (π : Measure S)
    (hπ : P ∘ₘ π = π) (g : S × S → ℝ) (v : ℕ → S → ℝ)
    (hv : ∀ l, ∃ C, ∀ x, |v l x| ≤ C) (e : ℕ → S → ℝ≥0∞) (he : ∀ l, Measurable (e l))
    (hm : Tendsto (fun l ↦ ∫⁻ x, e l x ∂π) atTop (𝓝 0))
    (htail : ∀ᵐ x ∂π, ∃ C > (0:ℝ), ∀ l, ∀ b > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      (fixedStartLaw P x).real (Clock.crosses (fun ω ↦ Clock.edgeSum
        (fun x y ↦ residual g v l (x,y)) ω) (2^j) (b * Real.sqrt ((2^j : ℕ) : ℝ))) ≤
        C * normalizedOccupation P (e l) (2^j) x / b^2 + δ) :
    ∀ᵐ x ∂π, ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ (fixedStartLaw P x).real
      (Clock.crosses (fun ω ↦ Clock.edgeSum (fun x y ↦ g (x,y)) ω) n (ε * Real.sqrt n))) atTop (𝓝 0) := by
  obtain ⟨φ,_,hsel⟩ := WeightedClock.fixedStart_occupation_selection P π hπ e he hm
  choose B hB using hv
  filter_upwards [htail,hsel] with x hx hselx
  obtain ⟨C,hC,hres⟩ := hx
  apply dyadic_crossing_to_all
  intro ε hε
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall (fun _ ↦ hb.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro η hη
  let b := ε/2
  have hb : 0 < b := by dsimp [b]; positivity
  let c := η * b^2 / (4*C)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨l,hl⟩ := (hselx (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)).exists
  have hocc (n : ℕ) (hn : 0 < n) : normalizedOccupation P (e (φ l)) n x ≤ c :=
    occupation_real_le P hn hc.le ((WeightedClock.fixedStart_occupation P x (he _) n).symm ▸ hl n)
  have hdy : Tendsto (fun j : ℕ ↦ Real.sqrt ((2^j : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))))
  have hlarge := ((tendsto_const_mul_atTop_of_pos hb).2 hdy).eventually_ge_atTop (2 * B (φ l))
  filter_upwards [hlarge, hres (φ l) b hb (η/2) (by positivity)] with j hlargej hresj
  have hsub : Clock.crosses (fun ω ↦ Clock.edgeSum (fun x y ↦ g (x,y)) ω) (2^j)
      (ε * Real.sqrt ((2^j : ℕ) : ℝ)) ⊆
      Clock.crosses (fun ω ↦ Clock.edgeSum (fun x y ↦ residual g v (φ l) (x,y)) ω)
        (2^j) (b * Real.sqrt ((2^j : ℕ) : ℝ)) := by
    rintro ω ⟨k,hk,hcross⟩
    refine ⟨k,hk,?_⟩
    have hsplit := Clock.residual_edgeSum (fun x y ↦ g (x,y)) (v (φ l)) ω k
    change ε * Real.sqrt ((2^j : ℕ) : ℝ) < |Clock.edgeSum (fun x y ↦ g (x,y)) ω k| at hcross
    rw [hsplit] at hcross
    have hgrad := abs_sub (v (φ l) (ω k)) (v (φ l) (ω 0))
    have htri := abs_add_le (Clock.edgeSum (fun x y ↦ g (x,y) - (v (φ l) y - v (φ l) x)) ω k)
      (v (φ l) (ω k) - v (φ l) (ω 0))
    change b * Real.sqrt ((2^j : ℕ) : ℝ) < |Clock.edgeSum (fun x y ↦ g (x,y) - (v (φ l) y - v (φ l) x)) ω k|
    dsimp only [b] at hlargej ⊢
    linarith [hB (φ l) (ω k),hB (φ l) (ω 0)]
  have hbound := (measureReal_mono (μ := fixedStartLaw P x) hsub).trans hresj
  have hcEq : C * c / b^2 = η/4 := by
    dsimp only [c]
    field_simp
  have hbound' : C * normalizedOccupation P (e (φ l)) (2^j) x / b^2 ≤ η/4 := by
    rw [← hcEq]
    gcongr
    exact hocc _ (pow_pos (by decide) _)
  linarith

end QuenchedKV.Closure

namespace QuenchedKV.Closure

open Corrector
variable {S : Type*} [MeasurableSpace S]

/-- The exact ENNReal tail estimate returned by the fixed-start martingale approximation. -/
def DyadicTail (P : Kernel S S) [IsMarkovKernel P] (a : S × S → ℝ) (x : S) (C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ t > C, ∀ δ > (0:ℝ), ∀ᶠ j : ℕ in atTop,
    (fixedStartLaw P x) {ω | ∃ k ≤ 2^j, ε * Real.sqrt ((2^j : ℕ) : ℝ) ≤ |Approximation.edgeSum a k ω|} ≤
      ENNReal.ofReal δ + ENNReal.ofReal ((4/ε^2)*t)

lemma DyadicTail.mono {P : Kernel S S} [IsMarkovKernel P] {a : S × S → ℝ} {x : S} {C C' : ℝ}
    (h : DyadicTail P a x C) (hC : C ≤ C') : DyadicTail P a x C' :=
  fun ε hε t ht ↦ h ε hε t (hC.trans_lt ht)

lemma DyadicTail.real_bound {P : Kernel S S} [IsMarkovKernel P] {a : S × S → ℝ} {x : S} {C : ℝ}
    (h : DyadicTail P a x C) {b t δ : ℝ} (hb : 0 < b) (ht : C < t) (ht0 : 0 ≤ t) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, (fixedStartLaw P x).real (Clock.crosses (fun ω ↦ Clock.edgeSum
      (fun x y ↦ a (x,y)) ω) (2^j) (b * Real.sqrt ((2^j : ℕ) : ℝ))) ≤ (4/b^2)*t + δ := by
  filter_upwards [h b hb t ht δ hδ] with j hj
  have hsub : Clock.crosses (fun ω ↦ Clock.edgeSum (fun x y ↦ a (x,y)) ω) (2^j)
      (b * Real.sqrt ((2^j : ℕ) : ℝ)) ⊆
      {ω | ∃ k ≤ 2^j, b * Real.sqrt ((2^j : ℕ) : ℝ) ≤ |Approximation.edgeSum a k ω|} := by
    rintro ω ⟨k,hk,ha⟩
    exact ⟨k,hk,ha.le⟩
  have hbnd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
    ((measure_mono hsub).trans hj)
  have hcoeff : 0 ≤ (4/b^2)*t := mul_nonneg (by positivity) ht0
  simpa only [Measure.real, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofReal hcoeff, add_comm δ] using hbnd

/-- Density only needs arbitrarily small residual budgets at each individual start.
The selected bounded potentials may depend on the start. All time horizons are included. -/
theorem closure_of_small_budgets (P : Kernel S S) [IsMarkovKernel P] (x : S)
    (g : S × S → ℝ) (v : ℕ → S → ℝ) (hv : ∀ l, ∃ C, ∀ y, |v l y| ≤ C)
    (hsmall : ∀ c > (0:ℝ), ∃ l : ℕ, DyadicTail P (residual g v l) x c) :
    ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ (fixedStartLaw P x).real
      (Clock.crosses (fun ω ↦ Clock.edgeSum (fun x y ↦ g (x,y)) ω) n (ε * Real.sqrt n))) atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun l ↦ 1 / ((l : ℝ)+1)
  have hc (l : ℕ) : 0 < c l := by dsimp [c]; positivity
  choose idx hidx using fun j ↦ hsmall (c j) (hc j)
  choose B hB using hv
  apply dyadic_crossing_to_all
  apply Clock.closure_under_bounded_gradients (fixedStartLaw P x) (fun ω ↦ ω) (fun x y ↦ g (x,y))
    (fun l ↦ v (idx l)) (fun l ↦ B (idx l)) (fun l ↦ 8*c l) (fun l ↦ hB (idx l))
  · have hlim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (8:ℝ))).mul hlim
  · exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)))
  · intro l b hb δ hδ
    have h := (hidx l).real_bound hb (show c l < 2*c l by linarith [hc l])
      (show 0 ≤ 2*c l by positivity [hc l]) hδ
    filter_upwards [h] with j hj
    rw [show 4/b^2 * (2*c l) + δ = 8*c l / b^2 + δ by ring] at hj
    exact hj

/-- Passing from strict real crossing probabilities to the usual weak-threshold
outer probabilities preserves convergence to zero. -/
theorem weak_crossings_of_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (F : Ω → ℕ → ℝ)
    (h : ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ μ.real (Clock.crosses F n (ε * Real.sqrt n)))
      atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ μ {ω | ∃ k ≤ n, ε * Real.sqrt n ≤ |F ω k|}) atTop (𝓝 0) := by
  intro ε hε
  have hhalf := h (ε/2) (half_pos hε)
  have hzero : Tendsto (fun n : ℕ ↦ μ (Clock.crosses F n (ε/2*Real.sqrt n))) atTop (𝓝 0) := by
    have hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hhalf
    simpa only [Function.comp_def, ENNReal.ofReal_zero, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero (.of_forall fun _ ↦ zero_le)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply measure_mono
  rintro ω ⟨k,hk,hk'⟩
  refine ⟨k,hk,lt_of_lt_of_le ?_ hk'⟩
  exact mul_lt_mul_of_pos_right (half_lt_self hε) (Real.sqrt_pos.mpr (by exact_mod_cast hn))

/-- This is the finite-energy precondition in Hopf's selection theorem, derived directly
from the concrete edge current and its bounded-potential approximants. -/
theorem edge_current_energy_selection {P : Kernel S S} [IsMarkovKernel P] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π) {f : S → ℝ} {v : ℝ} (D : EdgeCurrent P π f v) :
    ∃ φ : ℕ → ℕ, (∀ j, j ≤ φ j) ∧ ∀ᵐ x ∂π, ∀ c > (0:ℝ), ∀ᶠ l in atTop, ∀ n : ℕ, 0 < n →
      normalizedOccupation P (rowEnergy P (residual D.field D.potential (φ l))) n x ≤ c := by
  let a := residual D.field D.potential
  have ha (l : ℕ) : Measurable (a l) := D.measurable_field.sub
    (((D.measurable_potential l).comp measurable_snd).sub ((D.measurable_potential l).comp measurable_fst))
  have h2 (l : ℕ) : MemLp (a l) 2 (π ⊗ₘ P) := by
    obtain ⟨B,hB⟩ := D.bounded_potential l
    have hv : MemLp (D.potential l) 2 π := MemLp.of_bound (D.measurable_potential l).aestronglyMeasurable B
      (.of_forall hB)
    exact D.memLp_field.sub ((hv.comp_measurePreserving (KernelOperator.second_preserves P π hπ)).sub
      (hv.comp_measurePreserving (KernelOperator.first_preserves P π)))
  have he (l : ℕ) := rowEnergy_measurable P (ha l)
  have hlim : Tendsto (fun l ↦ ∫⁻ x, rowEnergy P (a l) x ∂π) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp D.error_tendsto
    simpa only [rowEnergy_lintegral P π (ha _) (h2 _), a, residual, Function.comp_def, ENNReal.ofReal_zero] using h
  obtain ⟨φ,hφ,hs⟩ := WeightedClock.fixedStart_occupation_selection P π hπ _ he hlim
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hs] with x hx c hc
  filter_upwards [hx (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)] with l hl n hn
  apply occupation_real_le P hn hc.le
  exact (WeightedClock.fixedStart_occupation P x (he _) n).symm ▸ hl n

/-- A fixed multiplier on the small occupation budget suffices. It may vary with the
initial state. Both the tail budgets and the occupation selection are pointwise. -/
theorem edge_current_quenched_of_occupation {P : Kernel S S} [IsMarkovKernel P] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π) {f : S → ℝ} {v : ℝ} (D : EdgeCurrent P π f v)
    (himp : ∀ᵐ x ∂π, ∃ M > (0:ℝ), ∀ l c, 0 < c →
      (∀ j : ℕ, normalizedOccupation P (rowEnergy P (residual D.field D.potential l)) (2^j) x ≤ c) →
      DyadicTail P (residual D.field D.potential l) x (M*c)) :
    ∀ᵐ x ∂π, ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ (fixedStartLaw P x)
      {ω | ∃ k ≤ n, ε * Real.sqrt n ≤ |Approximation.edgeSum D.field k ω|}) atTop (𝓝 0) := by
  obtain ⟨φ,_,hsel⟩ := edge_current_energy_selection hπ D
  filter_upwards [hsel,himp] with x hx htransfer
  obtain ⟨M,hM,htransfer⟩ := htransfer
  apply weak_crossings_of_real
  apply closure_of_small_budgets P x D.field D.potential D.bounded_potential
  intro c hc
  obtain ⟨l,hl⟩ := (hx (c/M) (div_pos hc hM)).exists
  refine ⟨φ l,?_⟩
  have ht := htransfer (φ l) (c/M) (div_pos hc hM) (fun j ↦ hl (2^j) (pow_pos (by decide) _))
  rwa [show M * (c / M) = c by field_simp] at ht

/-- The alternate uniform mean-energy formulation of the residual theorem. -/
theorem edge_current_quenched_of_energy {P : Kernel S S} [IsMarkovKernel P] {π : Measure S}
    {f : S → ℝ} {v : ℝ} (D : EdgeCurrent P π f v)
    (h : ∀ l, ∀ᵐ x ∂π, DyadicTail P (residual D.field D.potential l) x
      (∫ z, (residual D.field D.potential l z)^2 ∂(π ⊗ₘ P))) :
    ∀ᵐ x ∂π, ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ (fixedStartLaw P x)
      {ω | ∃ k ≤ n, ε * Real.sqrt n ≤ |Approximation.edgeSum D.field k ω|}) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply weak_crossings_of_real
  apply closure_of_small_budgets P x D.field D.potential D.bounded_potential
  intro c hc
  obtain ⟨l,hl⟩ := ((tendsto_order.1 D.error_tendsto).2 c hc).exists
  exact ⟨l,(hx l).mono hl.le⟩

end QuenchedKV.Closure
end PartClosure

section PartEnvelope
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace

namespace QuenchedKV.Envelope

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dyadic resolvent sum is controlled by the Dirichlet dual norm.
The proof telescopes inner products and therefore also applies when no spectral
measure has been chosen. -/
theorem summable_resolvent_energy (A : H →ₗ[ℝ] H)
    (hsymm : ∀ v z, ⟪A v, z⟫_ℝ = ⟪v, A z⟫_ℝ)
    (hpos : ∀ v, 0 ≤ ⟪v, A v⟫_ℝ)
    (h : H) (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ v, ⟪h, v⟫_ℝ ≤ C * Real.sqrt ⟪v, A v⟫_ℝ)
    (rate : ℕ → ℝ) (u : ℕ → H) (hrate : ∀ j, 0 < rate j)
    (hhalf : ∀ j, 2 * rate (j+1) = rate j)
    (hres : ∀ j, rate j • u j + A (u j) = h) :
    Summable (fun j ↦ rate j * ‖u j‖^2) := by
  have hscalar (j) : ⟪h, u j⟫_ℝ = rate j * ‖u j‖^2 + ⟪u j, A (u j)⟫_ℝ := by
    rw [← hres j, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (u j) (A (u j))]
  have hupper (j) : ⟪h, u j⟫_ℝ ≤ C^2 := by
    have hh := hdual (u j)
    have hnon := mul_nonneg (hrate j).le (sq_nonneg ‖u j‖)
    have hs := Real.sq_sqrt (hpos (u j))
    have hle : Real.sqrt ⟪u j, A (u j)⟫_ℝ ≤ C := by
      by_contra! hx
      nlinarith [mul_pos (sub_pos.mpr hx) (lt_of_le_of_lt hC hx), hscalar j]
    nlinarith [mul_le_mul_of_nonneg_left hle hC]
  have hpair (i j) : ⟪h, u j⟫_ℝ = rate i * ⟪u i, u j⟫_ℝ + ⟪A (u i), u j⟫_ℝ := by
    rw [← hres i, inner_add_left, real_inner_smul_left]
  have hstep (j) : rate j * ‖u j‖^2 ≤
      2 * (⟪h, u (j+1)⟫_ℝ - ⟪h, u j⟫_ℝ) := by
    let z := u (j+1) - u j
    have heq : rate (j+1) • z + A z = rate (j+1) • u j := by
      have e : rate (j+1) • u (j+1) + A (u (j+1)) =
          (rate (j+1) + rate (j+1)) • u j + A (u j) := by
        rw [← two_mul, hhalf j, hres (j+1), hres j]
      calc
        _ = (rate (j+1) • u (j+1) + A (u (j+1))) -
            (rate (j+1) • u j + A (u j)) := by simp only [z, smul_sub, map_sub]; abel
        _ = _ := by rw [e, add_smul]; abel
    have htest := congrArg (fun v : H ↦ ⟪v, z⟫_ℝ) heq
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at htest
    have hz : 0 ≤ rate (j+1) * ⟪u j,z⟫_ℝ := by
      rw [← htest, real_inner_comm z (A z)]
      exact add_nonneg (mul_nonneg (hrate _).le (sq_nonneg _)) (hpos z)
    have hcross : 0 ≤ ⟪u j, u (j+1)⟫_ℝ - ‖u j‖^2 := by
      have := nonneg_of_mul_nonneg_right hz (hrate _)
      simpa [z, inner_sub_right, real_inner_self_eq_norm_sq] using this
    have hpair₂ := hpair (j+1) j
    rw [real_inner_comm (u j) (u (j+1)), hsymm (u (j+1)) (u j),
      real_inner_comm (A (u j)) (u (j+1))] at hpair₂
    have hdelta : ⟪h, u (j+1)⟫_ℝ - ⟪h,u j⟫_ℝ =
        rate (j+1) * ⟪u j,u (j+1)⟫_ℝ := by
      rw [hpair j (j+1), hpair₂, ← hhalf j]
      ring
    rw [hdelta, ← hhalf j]
    nlinarith [mul_nonneg (hrate (j+1)).le hcross]
  apply summable_of_sum_range_le (c := 2*(C^2-⟪h,u 0⟫_ℝ))
    (fun j ↦ mul_nonneg (hrate j).le (sq_nonneg _))
  intro n
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2*(⟪h,u (j+1)⟫_ℝ-⟪h,u j⟫_ℝ) :=
      Finset.sum_le_sum (fun j _ ↦ hstep j)
    _ = 2*(⟪h,u n⟫_ℝ - ⟪h,u 0⟫_ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ ⟪h,u j⟫_ℝ) n]
    _ ≤ _ := by linarith [hupper n]

end Hilbert

section Functions
variable {E : Type*}

/-- Maximum of zero and the first n shifted resolvents. -/
def finiteMax (u : ℕ → E → ℝ) (c : ℕ → ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | n + 1, x => max (finiteMax u c n x) (u n x - c n)

theorem finiteMax_nonneg (u : ℕ → E → ℝ) (c : ℕ → ℝ) (n : ℕ) (x : E) :
    0 ≤ finiteMax u c n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem finiteMax_mono (u : ℕ → E → ℝ) (c : ℕ → ℝ) (x : E) :
    Monotone (fun n ↦ finiteMax u c n x) :=
  monotone_nat_of_le_succ (fun _ ↦ le_max_left _ _)

theorem le_finiteMax (u : ℕ → E → ℝ) (c : ℕ → ℝ) (x : E) {j n : ℕ}
    (hj : j < n) : u j x - c j ≤ finiteMax u c n x :=
  (le_max_right _ _).trans (finiteMax_mono u c x (Nat.succ_le_of_lt hj))

theorem exists_active (u : ℕ → E → ℝ) (c : ℕ → ℝ) (x : E) (n : ℕ)
    (hp : 0 < finiteMax u c n x) :
    ∃ j < n, finiteMax u c n x = u j x - c j := by
  induction n with
  | zero => exact absurd hp (lt_irrefl (0 : ℝ))
  | succ n ih =>
    by_cases h : finiteMax u c n x ≤ u n x - c n
    · exact ⟨n, Nat.lt_succ_self _, max_eq_right h⟩
    · have heq : finiteMax u c (n+1) x = finiteMax u c n x := max_eq_left (le_of_not_ge h)
      obtain ⟨j,hj,hval⟩ := ih (heq ▸ hp)
      exact ⟨j, Nat.lt_succ_of_lt hj, heq.trans hval⟩

theorem finiteMax_stabilizes (u : ℕ → E → ℝ) (c : ℕ → ℝ) (x : E)
    (hx : ∀ᶠ j in atTop, u j x ≤ c j) :
    ∃ k, ∀ n ≥ k, finiteMax u c n x = finiteMax u c k x := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hx
  refine ⟨k, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (max_eq_left ((sub_nonpos.mpr (hk n hn)).trans (finiteMax_nonneg u c n x))).trans ih

variable [MeasurableSpace E]

theorem measurable_finiteMax (u : ℕ → E → ℝ) (c : ℕ → ℝ)
    (hu : ∀ j, Measurable (u j)) (n : ℕ) : Measurable (finiteMax u c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.max ((hu n).sub measurable_const)

theorem memLp_finiteMax (μ : Measure E) [IsFiniteMeasure μ] (u : ℕ → E → ℝ)
    (c : ℕ → ℝ) (hu : ∀ j, MemLp (u j) 2 μ) (n : ℕ) :
    MemLp (finiteMax u c n) 2 μ := by
  induction n with
  | zero => exact memLp_const 0
  | succ n ih => exact ih.sup ((hu n).sub (memLp_const (c n)))

/-- An active member of the finite maximum is a subsolution after the positive
shift. The inequality is proved for the actual transition integral from x. -/
theorem max_subsolution_at (K : Kernel E E) [IsMarkovKernel K] (u : ℕ → E → ℝ)
    (c lam : ℕ → ℝ) (h : E → ℝ) (x : E) (n : ℕ)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, 0 ≤ lam j)
    (hu : ∀ j, MemLp (u j) 2 (K x))
    (hr : ∀ j, u j x - (∫ y, u j y ∂K x) = h x - lam j * u j x)
    (hpos : 0 < finiteMax u c n x) :
    finiteMax u c n x - (∫ y, finiteMax u c n y ∂K x) ≤ h x := by
  obtain ⟨j,hj,heq⟩ := exists_active u c x n hpos
  have hi : Integrable (u j) (K x) := (hu j).integrable (by norm_num)
  have hiV : Integrable (finiteMax u c n) (K x) :=
    (memLp_finiteMax (K x) u c hu n).integrable (by norm_num)
  have hmono := integral_mono (hi.sub (integrable_const (c j))) hiV
    (fun y ↦ le_finiteMax u c y hj)
  change (∫ y, u j y - c j ∂K x) ≤ _ at hmono
  rw [integral_sub hi (integrable_const (c j))] at hmono
  simp only [integral_const, probReal_univ, one_smul] at hmono
  have hnon : 0 ≤ u j x := by linarith [hc j]
  linarith [hr j, mul_nonneg (hl j) hnon]

end Functions
end QuenchedKV.Envelope
end PartEnvelope

section PartEnvelopeLimit
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal InnerProductSpace

namespace QuenchedKV.Envelope
open QuenchedKV.KernelOperator
open QuenchedKV.Maximal

variable {E : Type*} [MeasurableSpace E]
variable (K : Kernel E E) [IsMarkovKernel K] (μ : Measure E) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem state_norm_sq (v : StateL2 μ) :
    ∫ x, (v x)^2 ∂μ = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  simp [pow_two]

omit [IsMarkovKernel K] [IsProbabilityMeasure μ] in
theorem row_memLp_ae (hμ : K ∘ₘ μ = μ) (v : StateL2 μ) :
    ∀ᵐ x ∂μ, MemLp v 2 (K x) := by
  have hi : Integrable (fun y ↦ (v y)^2) (K ∘ₘ μ) := by
    rw [hμ]
    exact (Lp.memLp v).integrable_sq
  filter_upwards [((Measure.integrable_comp_iff hi.aestronglyMeasurable).mp hi).1]
    with x hx
  exact (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable v).aestronglyMeasurable).2 hx

theorem ae_rows_of_ae (hμ : K ∘ₘ μ = μ) {v z : E → ℝ} (hvz : v =ᵐ[μ] z) :
    ∀ᵐ x ∂μ, v =ᵐ[K x] z := by
  have hp := (second_preserves K μ hμ).quasiMeasurePreserving.ae hvz
  exact Measure.ae_ae_of_ae_compProd hp

theorem grad_norm_eq_edgeEnergy (hμ : K ∘ₘ μ = μ) (v : StateL2 μ) :
    edgeEnergy (μ ⊗ₘ K) v = ENNReal.ofReal (‖grad K μ hμ v‖ ^ 2) := by
  let d := grad K μ hμ v
  rw [← state_norm_sq (μ ⊗ₘ K) d, ofReal_integral_eq_lintegral_ofReal (Lp.memLp d).integrable_sq
    (ae_of_all _ (fun x ↦ sq_nonneg _))]
  apply lintegral_congr_ae
  filter_upwards [gradient_ae K μ hμ v] with z hz
  dsimp [d] at *
  rw [hz]

/-- The uniform energy bound for finite maxima, proved from the Dirichlet
dual estimate and the actual row equations, including the passage between
L² representatives and their transition integrals. -/
theorem finiteMax_edgeEnergy_le (hμ : K ∘ₘ μ = μ) (u : ℕ → StateL2 μ) (h : StateL2 μ)
    (c rate : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (hrate : ∀ j, 0 ≤ rate j)
    (hres : ∀ j, ∀ᵐ x ∂μ,
      u j x - (∫ y, u j y ∂K x) = h x - rate j * u j x)
    (C : ℝ) (hC : 0 ≤ C) (hdual : ∀ z : StateL2 μ,
      ⟪h,z⟫_ℝ ≤ C * Real.sqrt ⟪z, z - markov K μ hμ z⟫_ℝ) (n : ℕ) :
    edgeEnergy (μ ⊗ₘ K) (finiteMax (fun j x ↦ u j x) c n) ≤ ENNReal.ofReal (2 * C^2) := by
  let F := finiteMax (fun j x ↦ u j x) c n
  have hLp : MemLp F 2 μ := memLp_finiteMax μ _ _ (fun j ↦ Lp.memLp (u j)) n
  let V := hLp.toLp F
  let H := V - markov K μ hμ V
  have hVF : (V : E → ℝ) =ᵐ[μ] F := hLp.coeFn_toLp
  have hrows : ∀ᵐ x ∂μ, ∀ j, MemLp (fun y ↦ u j y) 2 (K x) :=
    ae_all_iff.mpr fun j ↦ row_memLp_ae K μ hμ (u j)
  have hD : ⟪V,H⟫_ℝ ≤ ⟪h,V⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) V H) (L2.integrable_inner (𝕜 := ℝ) h V)
    filter_upwards [hVF, ae_rows_of_ae K μ hμ hVF, Lp.coeFn_sub V (markov K μ hμ V),
      markov_ae K μ hμ V, hrows,
      ae_all_iff.mpr hres] with x hx hxrow hHx hq hL hR
    have he : H x = F x - ∫ y, F y ∂K x := by
      exact hHx.trans (congrArg₂ (· - ·) hx (hq.trans (integral_congr_ae hxrow)))
    have hnon := finiteMax_nonneg (fun j x ↦ u j x) c n x
    by_cases hpos : 0 < F x
    · have hpoint := max_subsolution_at K (fun j x ↦ u j x) c rate h x n hc hrate hL hR hpos
      change F x - (∫ y, F y ∂K x) ≤ h x at hpoint
      simp only [Real.inner_apply, hx, he]
      nlinarith [mul_le_mul_of_nonneg_right hpoint hnon]
    · have hzero : F x = 0 := le_antisymm (le_of_not_gt hpos) hnon
      simp [hx, hzero]
  have eGrad := gradient_energy K μ hμ V
  have hnon : 0 ≤ ⟪V,H⟫_ℝ := by
    change ‖grad K μ hμ V‖^2 = 2*⟪V,H⟫_ℝ at eGrad
    nlinarith [sq_nonneg ‖grad K μ hμ V‖]
  have hroot : Real.sqrt ⟪V,H⟫_ℝ ≤ C := by
    by_contra! hf
    have hh : ⟪h,V⟫_ℝ ≤ C * Real.sqrt ⟪V,H⟫_ℝ := hdual V
    nlinarith [Real.sq_sqrt hnon, mul_pos (sub_pos.mpr hf) (lt_of_le_of_lt hC hf)]
  have henergy : ‖grad K μ hμ V‖^2 ≤ 2*C^2 := by
    change ‖grad K μ hμ V‖^2 = 2*⟪V,H⟫_ℝ at eGrad
    nlinarith [Real.sq_sqrt hnon, sq_le_sq' (by linarith [Real.sqrt_nonneg ⟪V,H⟫_ℝ] : -C ≤ Real.sqrt ⟪V,H⟫_ℝ) hroot]
  have same : edgeEnergy (μ ⊗ₘ K) F = edgeEnergy (μ ⊗ₘ K) V := by
    apply lintegral_congr_ae
    filter_upwards [(first_preserves K μ).quasiMeasurePreserving.ae hVF,
      (second_preserves K μ hμ).quasiMeasurePreserving.ae hVF] with p hx hy
    change V p.1 = F p.1 at hx
    change V p.2 = F p.2 at hy
    simp [hx, hy]
  exact same ▸ ((grad_norm_eq_edgeEnergy K μ hμ V) ▸ ENNReal.ofReal_le_ofReal henergy)

/-- A pointwise finite upper envelope and Fatou's lemma on the symmetric edge measure. -/
theorem exists_finite_energy_envelope (hμ : K ∘ₘ μ = μ)
    (u : ℕ → E → ℝ) (hu : ∀ j, Measurable (u j)) (c : ℕ → ℝ)
    (hevent : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, u j x ≤ c j)
    (B : ℝ≥0∞) (hB : ∀ n, edgeEnergy (μ ⊗ₘ K) (finiteMax u c n) ≤ B) :
    ∃ V : E → ℝ, Measurable V ∧ edgeEnergy (μ ⊗ₘ K) V ≤ B ∧
      ∀ᵐ x ∂μ, ∀ j, u j x ≤ c j + V x := by
  let F := finiteMax u c
  let V := fun x ↦ ⨆ n, F n x
  have hm (n) : Measurable (F n) := measurable_finiteMax u c hu n
  have hmono (x) : Monotone (fun n ↦ F n x) := finiteMax_mono u c x
  have hbd : ∀ᵐ x ∂μ, BddAbove (Set.range (fun n ↦ F n x)) := by
    filter_upwards [hevent] with x hx
    obtain ⟨k,hk⟩ := finiteMax_stabilizes u c x hx
    exact ⟨F k x, by
      rintro _ ⟨n,rfl⟩
      by_cases h : n ≤ k
      · exact hmono x h
      · exact (hk n (Nat.le_of_not_ge h)).le⟩
  have hval : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (V x)) :=
    hbd.mono (fun x hx ↦ tendsto_atTop_ciSup (hmono x) hx)
  refine ⟨V, Measurable.iSup hm, ?_, ?_⟩
  · have hz : edgeEnergy (μ ⊗ₘ K) V =
        ∫⁻ z, liminf (fun j ↦ ENNReal.ofReal ((F j z.2 - F j z.1)^2)) atTop ∂(μ ⊗ₘ K) := by
      apply lintegral_congr_ae
      filter_upwards [(first_preserves K μ).quasiMeasurePreserving.ae hval,
        (second_preserves K μ hμ).quasiMeasurePreserving.ae hval] with p hp₁ hp₂
      exact (ENNReal.tendsto_ofReal ((hp₂.sub hp₁).pow 2)).liminf_eq.symm
    rw [hz]
    apply (lintegral_liminf_le (μ := μ ⊗ₘ K)
      (f := fun j (p : E × E) ↦ ENNReal.ofReal ((F j p.2 - F j p.1)^2)) ?_).trans
    · exact liminf_le_of_frequently_le' (.of_forall hB)
    · intro j
      exact ENNReal.measurable_ofReal.comp ((((hm j).comp measurable_snd).sub
        ((hm j).comp measurable_fst)).pow_const (2 : ℕ))
  · filter_upwards [hbd] with x hx j
    have := (le_finiteMax u c x (Nat.lt_succ_self j)).trans
      (le_ciSup hx (j+1))
    linarith


def horizon (j : ℕ) : ℕ := 2^j
noncomputable def rate (j : ℕ) : ℝ := ((horizon j : ℝ))⁻¹

theorem horizon_pos (j : ℕ) : 0 < horizon j := by unfold horizon; positivity
theorem rate_pos (j : ℕ) : 0 < rate j := inv_pos.mpr (Nat.cast_pos.mpr (horizon_pos j))
theorem rate_step (j : ℕ) : 2 * rate (j+1) = rate j := by
  simp [rate, horizon, pow_succ]

theorem dyadic_resolvents (hμ : K ∘ₘ μ = μ) (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K)
    (h : StateL2 μ) (C : ℝ) (hC : 0 ≤ C) (hdual : ∀ v : StateL2 μ,
      ⟪h,v⟫_ℝ ≤ C * Real.sqrt ⟪v, v - markov K μ hμ v⟫_ℝ) :
    ∃ u : ℕ → StateL2 μ,
      (∀ j, (1+rate j) • u j - markov K μ hμ (u j) = h) ∧
      (∀ j, ∀ᵐ x ∂μ, u j x - (∫ y, u j y ∂K x) = h x - rate j * u j x) ∧
      Summable (fun j ↦ rate j * ‖u j‖^2) := by
  choose u hu hr using (fun j ↦ resolvent_exists_ae K μ hμ (rate_pos j) h)
  refine ⟨u,hu,hr,?_⟩
  let A : StateL2 μ →ₗ[ℝ] StateL2 μ := LinearMap.id - (markov K μ hμ).toLinearMap
  apply summable_resolvent_energy A _ _ h C hC hdual rate u rate_pos rate_step
  · intro j
    change rate j • u j + (u j - markov K μ hμ (u j)) = h
    rw [← hu j, add_smul, one_smul]
    abel
  · intro f g
    change ⟪f - markov K μ hμ f, g⟫_ℝ = ⟪f,g - markov K μ hμ g⟫_ℝ
    rw [inner_sub_left, inner_sub_right]
    exact congrArg (fun w ↦ ⟪f,g⟫_ℝ - w) (symmetric K μ hμ hs f g)
  · intro f
    change 0 ≤ ⟪f,f-markov K μ hμ f⟫_ℝ
    nlinarith [gradient_energy K μ hμ f, sq_nonneg ‖grad K μ hμ f‖]

omit [IsProbabilityMeasure μ] in
theorem ae_eventual_cutoff (u : ℕ → StateL2 μ) (hsum : Summable (fun j ↦ rate j * ‖u j‖^2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ j in atTop, u j x ≤ δ * Real.sqrt (horizon j) := by
  let W := fun j x ↦ rate j * (u j x)^2
  have hI (j) : Integrable (W j) μ := (Lp.memLp (u j)).integrable_sq.const_mul _
  have hW : Summable (fun j ↦ ∫ x, W j x ∂μ) := by
    simpa only [W, integral_const_mul, state_norm_sq] using hsum
  filter_upwards [QuenchedKV.Approximation.ae_tendsto_zero_of_summable_integral μ W hI
      (fun j x ↦ mul_nonneg (rate_pos _).le (sq_nonneg _)) hW] with x hx
  filter_upwards [(tendsto_order.1 hx).2 (δ^2) (sq_pos_of_pos hδ)] with j hj
  have hN : (0:ℝ) < horizon j := Nat.cast_pos.mpr (horizon_pos j)
  have hbound : (u j x)^2 < (horizon j : ℝ) * δ^2 :=
    (inv_mul_lt_iff₀ hN).1 hj
  have hr : (δ * Real.sqrt (horizon j))^2 = (horizon j : ℝ) * δ^2 := by
    rw [mul_pow, Real.sq_sqrt hN.le, mul_comm]
  have h0 : 0 ≤ δ * Real.sqrt (horizon j) := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  rw [← hr] at hbound
  nlinarith [abs_lt_of_sq_lt_sq' hbound h0]

theorem upper_resolvent_envelope (hμ : K ∘ₘ μ = μ) (u : ℕ → StateL2 μ) (h : StateL2 μ)
    (hres : ∀ j, ∀ᵐ x ∂μ, u j x - (∫ y, u j y ∂K x) = h x - rate j * u j x)
    (hsum : Summable (fun j ↦ rate j * ‖u j‖^2))
    (C : ℝ) (hC : 0 ≤ C) (hdual : ∀ z : StateL2 μ,
      ⟪h,z⟫_ℝ ≤ C * Real.sqrt ⟪z,z-markov K μ hμ z⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : E → ℝ, Measurable V ∧ edgeEnergy (μ ⊗ₘ K) V ≤ ENNReal.ofReal (2*C^2) ∧
      ∀ᵐ x ∂μ, ∀ j, u j x ≤ δ * Real.sqrt (horizon j) + V x := by
  apply exists_finite_energy_envelope K μ hμ _ (fun j ↦ (Lp.stronglyMeasurable (u j)).measurable)
    _ (ae_eventual_cutoff μ u hsum hδ)
  exact finiteMax_edgeEnergy_le K μ hμ u h _ rate
    (fun j ↦ mul_nonneg hδ.le (Real.sqrt_nonneg _)) (fun j ↦ (rate_pos j).le) hres C hC hdual

end QuenchedKV.Envelope
end PartEnvelopeLimit

section PartEnvelopePath
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace QuenchedKV.Envelope
open QuenchedKV.KernelOperator QuenchedKV.Maximal

variable {E : Type*} [MeasurableSpace E]

/-- The dual energy estimate for the negative row mean of any antisymmetric edge field. -/
theorem divergence_energy_dual (K : Kernel E E) [IsMarkovKernel K]
    (μ : Measure E) [IsProbabilityMeasure μ] (hinv : K ∘ₘ μ = μ)
    (hs : (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K) (b : EdgeL2 K μ)
    (hb : ∀ᵐ z ∂μ ⊗ₘ K, b (Prod.swap z) = -b z) (v : StateL2 μ) :
    ⟪-conditionalRow K μ b,v⟫_ℝ ≤ ‖b‖ * Real.sqrt ⟪v,v - markov K μ hinv v⟫_ℝ := by
  have hid := divergence_gradient K μ hinv hs b hb v
  have hg := gradient_energy K μ hinv v
  have h0 : 0 ≤ ⟪v,v - markov K μ hinv v⟫_ℝ := by nlinarith [sq_nonneg ‖grad K μ hinv v‖]
  have hle : ‖grad K μ hinv v‖ ≤ 2 * Real.sqrt ⟪v,v - markov K μ hinv v⟫_ℝ := by
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg ⟪v,v - markov K μ hinv v⟫_ℝ,
      norm_nonneg (grad K μ hinv v)]
  have hcs := real_inner_le_norm b (grad K μ hinv v)
  linarith [mul_le_mul_of_nonneg_left hle (norm_nonneg b)]

/-- Both signs of a resolvent have finite-energy majorants at any accuracy. -/
theorem two_resolvent_envelopes (K : Kernel E E) [IsMarkovKernel K]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : K ∘ₘ μ = μ)
    (u : ℕ → StateL2 μ) (h : StateL2 μ)
    (hres : ∀ j, ∀ᵐ x ∂μ, u j x - (∫ y, u j y ∂K x) = h x - rate j * u j x)
    (hsum : Summable (fun j ↦ rate j * ‖u j‖^2))
    (C : ℝ) (hC : 0 ≤ C) (hdual : ∀ z : StateL2 μ,
      ⟪h,z⟫_ℝ ≤ C * Real.sqrt ⟪z,z-markov K μ hμ z⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ V W : E → ℝ, Measurable V ∧ Measurable W ∧ edgeEnergy (μ ⊗ₘ K) V ≠ ⊤ ∧
      edgeEnergy (μ ⊗ₘ K) W ≠ ⊤ ∧ ∀ᵐ x ∂μ, ∀ j,
          u j x ≤ δ * Real.sqrt (horizon j) + V x ∧
          -(u j x) ≤ δ * Real.sqrt (horizon j) + W x := by
  have hdneg (z : StateL2 μ) :
      ⟪-h,z⟫_ℝ ≤ C * Real.sqrt ⟪z,z-markov K μ hμ z⟫_ℝ := by
    have he : -z - markov K μ hμ (-z) = -(z - markov K μ hμ z) := by rw [map_neg]; abel
    have h' := hdual (-z)
    rw [he,inner_neg_right,inner_neg_left,inner_neg_right,neg_neg] at h'
    simpa only [inner_neg_left] using h'
  have hneg (j) : ∀ᵐ x ∂μ,
      (-u j) x - (∫ y, (-u j) y ∂K x) = (-h) x - rate j * (-u j) x := by
    filter_upwards [Lp.coeFn_neg (u j), Lp.coeFn_neg h,
      ae_rows_of_ae K μ hμ (Lp.coeFn_neg (u j)), hres j] with x hux hhx hur he
    rw [integral_congr_ae hur]
    simp only [Pi.neg_apply,integral_neg]
    change (-u j) x - -(∫ y, u j y ∂K x) = (-h) x - rate j * (-u j) x
    change (-u j) x = -(u j x) at hux
    change (-h) x = -(h x) at hhx
    rw [hux,hhx]
    linarith
  obtain ⟨V,hV,hVE,hVx⟩ := upper_resolvent_envelope K μ hμ u h hres hsum C hC hdual hδ
  obtain ⟨W,hW,hWE,hWx⟩ := upper_resolvent_envelope K μ hμ (fun j ↦ -u j) (-h)
    hneg (by simpa only [norm_neg] using hsum) C hC hdneg hδ
  refine ⟨V,W,hV,hW,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVE,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWE,?_⟩
  filter_upwards [hVx,hWx,ae_all_iff.mpr (fun j ↦ Lp.coeFn_neg (u j))] with x hx hy hnegat j
  exact ⟨hx j, by simpa only [hnegat j,Pi.neg_apply] using hy j⟩

theorem horizon_atTop : Tendsto horizon atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))

theorem original_energy_finite (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (e : E → ℝ≥0) (he : Measurable e)
    (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ⊤) (v : E → ℝ) (hv : Measurable v)
    (hE : edgeEnergy (Clock.clockLaw π e ⊗ₘ Clock.slowed P e he) v ≠ ⊤) :
    edgeEnergy (π ⊗ₘ P) v ≠ ⊤ := by
  let F := fun p : E × E ↦ ENNReal.ofReal ((v p.2 - v p.1)^2)
  have hs := Clock.normalized_edge_integral P π e he F (by dsimp [F]; fun_prop)
    (fun x ↦ by simp [F])
  have hZ : Clock.weighted π e Set.univ ≠ ⊤ := by
    rw [Clock.weighted_mass]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hfin⟩
  change (∫⁻ p, F p ∂(Clock.clockLaw π e ⊗ₘ Clock.slowed P e he)) ≠ ⊤ at hE
  rw [hs] at hE
  change (∫⁻ p, F p ∂(π ⊗ₘ P)) ≠ ⊤
  intro hinf
  exact hE (by rw [hinf,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hZ)])

theorem boundary_of_envelopes {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    (π : Measure E) (Y : ℕ → Ω → E) (hY : ∀ k, MeasurePreserving (Y k) law π)
    (Γ : Measure (E×E)) (q : ℝ≥0) (hmax : WeakMaximalInequality law Γ Y q)
    (u : ℕ → E → ℝ)
    (henv : ∀ δ > 0, ∃ V W : E → ℝ, Measurable V ∧ Measurable W ∧
      edgeEnergy Γ V ≠ ⊤ ∧ edgeEnergy Γ W ≠ ⊤ ∧
      ∀ᵐ x ∂π, ∀ j, u j x ≤ δ * Real.sqrt (horizon j) + V x ∧
        -(u j x) ≤ δ * Real.sqrt (horizon j) + W x) :
    ∀ᵐ ω ∂law, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ horizon j,
      |u j (Y k ω)| / Real.sqrt (horizon j) < ε := by
  let d := fun l : ℕ ↦ 1/((l:ℝ)+1)
  have hd (l) : 0 < d l := by dsimp [d]; positivity
  choose V W hV hW hVE hWE hpoint using fun l : ℕ ↦ henv (d l) (hd l)
  have hVp l := finite_energy_overshoot_of_maximal law Γ Y q hmax (V l) (hV l) (hVE l)
  have hWp l := finite_energy_overshoot_of_maximal law Γ Y q hmax (W l) (hW l) (hWE l)
  have hcoord (l k : ℕ) := (hY k).quasiMeasurePreserving.ae (hpoint l)
  filter_upwards [ae_all_iff.mpr hVp,ae_all_iff.mpr hWp,
    ae_all_iff.mpr (fun l ↦ ae_all_iff.mpr (hcoord l))] with ω hvo hwo hpt ε hε
  obtain ⟨l,hl⟩ := exists_nat_gt (2/ε)
  have hsmall : d l < ε/2 := by
    have hm := (div_lt_iff₀ hε).1 hl
    rw [show d l = 1/((l:ℝ)+1) from rfl, div_lt_iff₀ (by positivity)]
    linarith
  have h1 := (tendsto_order.1 ((hvo l).comp horizon_atTop)).2 (ε/2) (by positivity)
  have h2 := (tendsto_order.1 ((hwo l).comp horizon_atTop)).2 (ε/2) (by positivity)
  filter_upwards [h1,h2] with j hj1 hj2 k hk
  let r := Real.sqrt (horizon j)
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (horizon_pos _))
  have hn1 : V l (Y k ω) ≤ pathMaximum (fun i ↦ V l (Y i ω)) (horizon j) :=
    (le_abs_self _).trans (Finset.le_sup' (fun i ↦ |V l (Y i ω)|) (Finset.mem_range.mpr (by omega)))
  have hn2 : W l (Y k ω) ≤ pathMaximum (fun i ↦ W l (Y i ω)) (horizon j) :=
    (le_abs_self _).trans (Finset.le_sup' (fun i ↦ |W l (Y i ω)|) (Finset.mem_range.mpr (by omega)))
  change pathMaximum (fun i ↦ V l (Y i ω)) (horizon j) / r < ε/2 at hj1
  change pathMaximum (fun i ↦ W l (Y i ω)) (horizon j) / r < ε/2 at hj2
  obtain ⟨hu,hlow⟩ := hpt l k j
  change u j (Y k ω) ≤ d l*r + V l (Y k ω) at hu
  change -u j (Y k ω) ≤ d l*r + W l (Y k ω) at hlow
  change |u j (Y k ω)| / r < ε
  rw [div_lt_iff₀ hr,abs_lt]
  constructor <;> linarith [mul_lt_mul_of_pos_right hsmall hr,
    (div_lt_iff₀ hr).1 hj1, (div_lt_iff₀ hr).1 hj2]

end QuenchedKV.Envelope
end PartEnvelopePath

section PartWeightedResolvents
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace QuenchedKV.Envelope

open QuenchedKV.KernelOperator QuenchedKV.Maximal
variable {E : Type*} [MeasurableSpace E]

/-- All conclusions of the weighted resolvent construction refer to the
original transition kernel, its invariant probability, and its fixed-start laws. -/
structure WeightedResolventData (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    (e : E → ℝ≥0) (a : E × E → ℝ) where
  u : ℕ → StateL2 π
  row : ∀ j, ∀ᵐ x ∂π, u j x - (∫ y, u j y ∂P x) =
    -(∫ y, a (x,y) ∂P x) - (rate j * (1+(e x : ℝ))) * u j x
  integrable : ∀ j, Integrable (fun x ↦ (1+(e x : ℝ))*(u j x)^2) π
  budget : Summable (fun j ↦ rate j * ∫ x, (1+(e x : ℝ))*(u j x)^2 ∂π)
  boundary : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ ε > 0, ∀ᶠ j in atTop,
    ∀ k ≤ horizon j, |u j (ω k)| / Real.sqrt (horizon j) < ε
  drift : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ ε > 0, ∀ᶠ j in atTop,
    ∀ k ≤ horizon j,
      |(∑ i ∈ Finset.range k, rate j * ((1 + (e (ω i) : ℝ))*u j (ω i))) /
        Real.sqrt (horizon j)| < ε

theorem memLp_slowed_edge (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (e : E → ℝ≥0) (he : Measurable e)
    (a : E × E → ℝ) (ha : Measurable a) (hz : ∀ x, a (x,x) = 0)
    (hL : MemLp a 2 (π ⊗ₘ P)) : MemLp a 2 (Clock.clockLaw π e ⊗ₘ Clock.slowed P e he) := by
  have hn (z : E×E) : 0 ≤ (a z)^2 := sq_nonneg _
  apply (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2
  refine ⟨(ha.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]
  rw [Clock.normalized_edge_integral P π e he (fun z ↦ ENNReal.ofReal ((a z)^2))
    (by fun_prop) (fun x ↦ by simp [hz x])]
  have hZ : Clock.weighted π e Set.univ ≠ 0 := by rw [Clock.weighted_mass]; simp
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hZ).lt_top
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).1 hL.integrable_sq.2)

/-- Construct the actual triangular array for any antisymmetric edge and any
integrable holding weight, including the original-kernel path estimates. -/
theorem weighted_resolvent_data
    (P : Kernel E E) [IsMarkovKernel P] (π : Measure E) [IsProbabilityMeasure π]
    (hinv : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π))
    (e : E → ℝ≥0) (he : Measurable e) (hfin : (∫⁻ x, (e x : ℝ≥0∞) ∂π) ≠ ⊤)
    (a : E × E → ℝ) (ha : Measurable a) (hanti : ∀ z, a z.swap = -a z)
    (haπ : MemLp a 2 (π ⊗ₘ P)) : Nonempty (WeightedResolventData P π e a) := by
  let Q := Clock.slowed P e he
  let μ := Clock.clockLaw π e
  let : IsProbabilityMeasure μ := Clock.clockLaw_probability π e hfin
  have hμ : Q ∘ₘ μ = μ := Clock.slowed_invariant P π hs e he hfin
  have hqs : (μ ⊗ₘ Q).map Prod.swap = μ ⊗ₘ Q := Clock.slowed_edge_symmetry P π hs e he
  have hdiag (x) : a (x,x) = 0 := by have hv := hanti (x,x); change a (x,x) = -a (x,x) at hv; linarith
  have hL : MemLp a 2 (μ ⊗ₘ Q) := memLp_slowed_edge P π e he a ha hdiag haπ
  let b : EdgeL2 Q μ := hL.toLp a
  have hb : (b : E × E → ℝ) =ᵐ[μ ⊗ₘ Q] a := hL.coeFn_toLp
  have hswap : MeasurePreserving Prod.swap (μ ⊗ₘ Q) (μ ⊗ₘ Q) := ⟨measurable_swap,hqs⟩
  have hba : ∀ᵐ z ∂μ ⊗ₘ Q, b z.swap = -b z := by
    filter_upwards [hb,hswap.quasiMeasurePreserving.ae hb] with z hx hy
    exact hy.trans ((hanti z).trans (congrArg Neg.neg hx.symm))
  let h := -conditionalRow Q μ b
  have hdual := divergence_energy_dual Q μ hμ hqs b hba
  obtain ⟨v,_,hres,hsum⟩ := dyadic_resolvents Q μ hμ hqs h ‖b‖ (norm_nonneg _) hdual
  obtain ⟨u,hUV,hUi,hUs⟩ := WeightedClock.original_resolvent_classes π e he hfin v rate hsum
  have hcoord := fun k ↦ PathKernel.coord_preserves P π hinv k
  have hpaths : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ k j, u j (ω k) = v j (ω k) :=
    ErgodicTheory.trajectory_disintegration (historyKernel P) π <|
      ae_all_iff.mpr (fun k ↦ (hcoord k).quasiMeasurePreserving.ae (ae_all_iff.mpr hUV))
  have henv (δ : ℝ) (hδ : 0 < δ) := two_resolvent_envelopes Q μ hμ v h hres hsum
    ‖b‖ (norm_nonneg _) hdual hδ
  have hbd := boundary_of_envelopes (pathLaw P π) π (fun k ω ↦ ω k) hcoord (π ⊗ₘ P) 64
    (weak_maximal_of_swap P π hs) (fun j x ↦ v j x) (by
      intro δ hδ
      obtain ⟨V,W,hV,hW,hVE,hWE,hVW⟩ := henv δ hδ
      exact ⟨V,W,hV,hW,original_energy_finite P π e he hfin V hV hVE,
        original_energy_finite P π e he hfin W hW hWE,(Clock.clockLaw_ae_iff π e he hfin _).1 hVW⟩)
  have hslowSum : Summable (fun j ↦ (horizon j : ℝ)⁻¹ * ∫ x, (v j x)^2 ∂μ) := by
    simpa only [rate, state_norm_sq] using hsum
  have hdrift := WeightedClock.fixedStart_weighted_resolvent_drift P π hinv herg e he hfin
    horizon horizon_pos horizon_atTop (fun j x ↦ v j x) (fun j ↦ Lp.memLp (v j)) hslowSum
  refine ⟨⟨u,?_,hUi,hUs,?_,?_⟩⟩
  · intro j
    have hrow : ∀ᵐ x ∂μ, h x = -(∫ y, a (x,y) ∂Q x) := by
      filter_upwards [Lp.coeFn_neg (conditionalRow Q μ b), conditionalRow_ae Q μ b,
        Measure.ae_ae_of_ae_compProd hb] with x hh hx hy
      exact hh.trans (congrArg Neg.neg (hx.trans (integral_congr_ae hy)))
    have hai := ((Measure.integrable_compProd_iff
      ((haπ.integrable (by norm_num : (1:ℝ≥0∞)≤2)).1)).1 (haπ.integrable (by norm_num))).1
    filter_upwards [(Clock.clockLaw_ae_iff π e he hfin _).1 ((hres j).and hrow),
      hUV j,ae_rows_of_ae P π hinv (hUV j), row_memLp_ae P π hinv (u j),hai] with x hreq huv hur hui hax
    have hvi := (hui.integrable (by norm_num : (1:ℝ≥0∞)≤2)).congr hur
    have hS := WeightedClock.static_weighted_resolvent P e he
      (a := fun x y ↦ a (x,y)) ha hdiag (Lp.stronglyMeasurable (v j)).measurable x
      hvi hax (rate j) ((hreq.1).trans (by rw [hreq.2]))
    simpa only [huv,integral_congr_ae hur] using hS
  · filter_upwards [hpaths,ErgodicTheory.trajectory_disintegration (historyKernel P) π hbd]
      with x hx hy
    filter_upwards [hx,hy] with ω hω hbω
    simpa only [hω] using hbω
  · filter_upwards [hpaths,hdrift] with x hx hy
    filter_upwards [hx,hy] with ω hω ht
    simpa only [hω,rate] using ht

end QuenchedKV.Envelope
end PartWeightedResolvents

section PartCorrectorSubdiffusion
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped ENNReal NNReal Topology BigOperators
namespace QuenchedKV.CorrectorSubdiffusion
open Corrector
variable {S : Type*} [MeasurableSpace S]
variable (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
variable {f : S → ℝ} {v : ℝ}

noncomputable def holdingExcess (D : EdgeCurrent P π f v) : S → ℝ≥0 :=
  WeightedClock.excess P (D.memLp_field.toLp D.field)

omit [IsProbabilityMeasure π] in
lemma holdingExcess_measurable (D : EdgeCurrent P π f v) : Measurable (holdingExcess P π D) :=
  WeightedClock.measurable_excess P (Lp.stronglyMeasurable _).measurable

lemma holdingExcess_finite (D : EdgeCurrent P π f v) :
    (∫⁻ x, (holdingExcess P π D x : ℝ≥0∞) ∂π) ≠ ∞ := by
  unfold holdingExcess
  rw [WeightedClock.excess_lintegral_eq]
  exact ENNReal.ofReal_ne_top

omit [IsMarkovKernel P] [IsProbabilityMeasure π] in
lemma residual_measurable (D : EdgeCurrent P π f v) (l : ℕ) :
    Measurable (Closure.residual D.field D.potential l) :=
  D.measurable_field.sub (((D.measurable_potential l).comp measurable_snd).sub
    ((D.measurable_potential l).comp measurable_fst))

lemma residual_L2 (hπ : P ∘ₘ π = π) (D : EdgeCurrent P π f v) (l : ℕ) :
    MemLp (Closure.residual D.field D.potential l) 2 (π ⊗ₘ P) := by
  obtain ⟨B,hB⟩ := D.bounded_potential l
  have hv : MemLp (D.potential l) 2 π := MemLp.of_bound
    (D.measurable_potential l).aestronglyMeasurable B (.of_forall hB)
  exact D.memLp_field.sub ((hv.comp_measurePreserving (KernelOperator.second_preserves P π hπ)).sub
    (hv.comp_measurePreserving (KernelOperator.first_preserves P π)))

omit [IsMarkovKernel P] [IsProbabilityMeasure π] in
lemma residual_antisymmetric (D : EdgeCurrent P π f v) (l : ℕ) (z : S × S) :
    Closure.residual D.field D.potential l z.swap = -Closure.residual D.field D.potential l z := by
  unfold Closure.residual
  rw [D.antisymmetric]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

omit [IsMarkovKernel P] [IsProbabilityMeasure π] in
lemma residual_diagonal (D : EdgeCurrent P π f v) (l : ℕ) (x : S) :
    Closure.residual D.field D.potential l (x,x) = 0 := by simp [Closure.residual,D.diagonal]

/-- The same integrable holding weight controls every raw bounded-gradient
residual. The right-hand multiplicative constant may depend on the approximant. -/
theorem residual_energy_bound (hπ : P ∘ₘ π = π) (D : EdgeCurrent P π f v) (l : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂π,
      (∫ y, Closure.residual D.field D.potential l (x,y)^2 ∂P x) ≤
        B*(1+(holdingExcess P π D x : ℝ)) := by
  let G := D.memLp_field.toLp D.field
  let a := Closure.residual D.field D.potential l
  let ha := residual_L2 P π hπ D l
  let A := ha.toLp a
  have hr : (A : S × S → ℝ) =ᵐ[π ⊗ₘ P] a := ha.coeFn_toLp
  have hg : (G : S × S → ℝ) =ᵐ[π ⊗ₘ P] D.field := D.memLp_field.coeFn_toLp
  obtain ⟨B,hB⟩ := D.bounded_potential l
  have hgr : ∀ᵐ z ∂π ⊗ₘ P, A z = G z - (D.potential l z.2 - D.potential l z.1) := by
    filter_upwards [hr,hg] with z hz hz'
    rw [hz,hz']; rfl
  have h := WeightedClock.residual_local_energy P π G A (D.potential l) B hB hgr
  refine ⟨2+8*B^2,by positivity,?_⟩
  filter_upwards [h,Measure.ae_ae_of_ae_compProd hr] with x hx hrx
  have same : (∫ y, A (x,y)^2 ∂P x) = ∫ y, a (x,y)^2 ∂P x :=
    integral_congr_ae (hrx.mono fun y hy ↦ congrArg (·^2) hy)
  exact same ▸ hx

omit [IsMarkovKernel P] [IsProbabilityMeasure π] in
theorem residual_mean_energy_tendsto (D : EdgeCurrent P π f v) :
    Tendsto (fun l ↦ ∫ z, (Closure.residual D.field D.potential l z)^2 ∂(π ⊗ₘ P))
      atTop (𝓝 0) := D.error_tendsto

/-- A stationary edge almost-everywhere identity is inherited by every
finite partial edge sum, jointly in time under almost every fixed start. -/
theorem edgeSum_ae_fixedStart (hπ : P ∘ₘ π = π) {a b : S × S → ℝ}
    (h : a =ᵐ[π ⊗ₘ P] b) :
    ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ k : ℕ,
      Approximation.edgeSum a k ω = Approximation.edgeSum b k ω := by
  apply ErgodicTheory.trajectory_disintegration (historyKernel P) π
  have hh (i : ℕ) : ∀ᵐ ω ∂pathLaw P π, a (ω i,ω (i+1)) = b (ω i,ω (i+1)) := by
    let e := fun ω : ℕ → S ↦ (ω i,ω (i+1))
    have mp : MeasurePreserving e (pathLaw P π) (π ⊗ₘ P) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)), PathKernel.edge_stationary P π hπ i⟩
    exact mp.quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hh] with ω hω k
  exact Finset.sum_congr rfl (fun i _ ↦ hω i)

/-- Passing from any L² representative to the raw field preserves every
probability in the dyadic tail bound. -/
theorem dyadicTail_ae_congr (hπ : P ∘ₘ π = π) {a b : S × S → ℝ}
    (h : a =ᵐ[π ⊗ₘ P] b) :
    ∀ᵐ x ∂π, ∀ C : ℝ, Closure.DyadicTail P a x C ↔ Closure.DyadicTail P b x C := by
  filter_upwards [edgeSum_ae_fixedStart P π hπ h] with x hx C
  have he (n : ℕ) (s : ℝ) : (fixedStartLaw P x) {ω | ∃ k ≤ n, s ≤ |Approximation.edgeSum a k ω|} =
      (fixedStartLaw P x) {ω | ∃ k ≤ n, s ≤ |Approximation.edgeSum b k ω|} := by
    apply measure_congr
    filter_upwards [hx] with ω hω
    simp only [hω]
  unfold Closure.DyadicTail
  simp_rw [he]


omit [IsMarkovKernel P] in
/-- The nonnegative occupation defined by a finite sum and the canonical finite
occupation measure agree, including when the underlying observable is unbounded. -/
theorem normalizedOccupation_eq_toReal (e : S → ℝ≥0∞) (n : ℕ) (x : S) :
    Closure.normalizedOccupation P e n x = (∫⁻ y, e y ∂OccupationLimit.occupation P n x).toReal := by
  rw [OccupationLimit.occupation,lintegral_smul_measure,lintegral_finsetSum_measure]
  simp only [Closure.normalizedOccupation,WeightedClock.occupation,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_inv_mul]

/-- Transporting square integrals across representative choices is valid
simultaneously for the Cesàro occupation measures at all positive horizons. -/
theorem normalizedOccupation_rowEnergy_ae (hπ : P ∘ₘ π = π) (a : S × S → ℝ)
    (A : KernelOperator.EdgeL2 P π) (hrep : (A : S × S → ℝ) =ᵐ[π ⊗ₘ P] a) :
    ∀ᵐ x ∂π, ∀ n : ℕ, 0 < n →
      Closure.normalizedOccupation P (Closure.rowEnergy P a) n x =
        ∫ y, ∫ z, A (y,z)^2 ∂P y ∂OccupationLimit.occupation P n x := by
  let F := fun y ↦ ∫ z, A (y,z)^2 ∂P y
  have hiG := (Lp.memLp A).integrable_sq
  have hir := ((Measure.integrable_compProd_iff hiG.1).mp hiG).1
  have hrow : ∀ᵐ y ∂π, Closure.rowEnergy P a y = ENNReal.ofReal (F y) := by
    filter_upwards [hir,Measure.ae_ae_of_ae_compProd hrep] with y hy he
    unfold Closure.rowEnergy
    refine (lintegral_congr_ae (he.mono fun z hz ↦ congrArg (fun b : ℝ ↦ ENNReal.ofReal (b^2)) hz.symm)).trans ?_
    exact (ofReal_integral_eq_lintegral_ofReal hy (.of_forall fun z ↦ sq_nonneg _)).symm
  have hO (n : ℕ) := OccupationLimit.ae_occupation_of_ae P π hπ hrow n
  have hI (n : ℕ) : ∀ᵐ x ∂π, 0<n → Integrable F (OccupationLimit.occupation P n x) := by
    by_cases hn : 0<n
    · exact (OccupationLimit.ae_integrable_occupation P π hπ F
        (OccupationLimit.edge_square_rows_integrable P π A) n hn).mono fun x hx _ ↦ hx
    · exact .of_forall fun _ h ↦ (hn h).elim
  filter_upwards [ae_all_iff.mpr hO,ae_all_iff.mpr hI] with x hx ho n hn
  rw [normalizedOccupation_eq_toReal,lintegral_congr_ae (hx n),
    ←ofReal_integral_eq_lintegral_ofReal (ho n hn) (.of_forall fun y ↦
      integral_nonneg (fun z ↦ sq_nonneg (A (y,z))))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun y ↦ integral_nonneg fun z ↦ sq_nonneg _)


/-- With the common holding weight, the original-kernel dyadic tail for each
raw residual follows once its expected row energy is bounded at the starting
state. No global supremum bound on the original row energy is required. -/
private theorem residual_tail_from_occupation
    (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π))
    (D : EdgeCurrent P π f v) (l : ℕ) :
    ∀ᵐ x ∂π, ∀ c : ℝ, (∀ j : ℕ, Closure.normalizedOccupation P
      (Closure.rowEnergy P (Closure.residual D.field D.potential l)) (2^j) x ≤ c) →
        Closure.DyadicTail P (Closure.residual D.field D.potential l) x c := by
  let a := Closure.residual D.field D.potential l
  let e := holdingExcess P π D
  let w := fun x ↦ 1 + (e x : ℝ)
  let ha := residual_L2 P π hπ D l
  let A := ha.toLp a
  have hrep : (A : S × S → ℝ) =ᵐ[π ⊗ₘ P] a := ha.coeFn_toLp
  have hswap : MeasurePreserving Prod.swap (π ⊗ₘ P) (π ⊗ₘ P) := ⟨measurable_swap,hs⟩
  have hanti : ∀ᵐ z ∂π ⊗ₘ P, A z.swap = -A z := by
    filter_upwards [hrep,hswap.quasiMeasurePreserving.ae hrep] with z hx hy
    exact hy.trans ((residual_antisymmetric P π D l z).trans (congrArg Neg.neg hx.symm))
  have heA : ∀ᵐ x ∂π, (∫ y, A (x,y)^2 ∂P x) = ∫ y, a (x,y)^2 ∂P x :=
    (Measure.ae_ae_of_ae_compProd hrep).mono fun _ h ↦
      integral_congr_ae (h.mono fun _ hy ↦ congrArg (·^2) hy)
  have haA : ∀ᵐ x ∂π, (∫ y, A (x,y) ∂P x) = ∫ y, a (x,y) ∂P x :=
    (Measure.ae_ae_of_ae_compProd hrep).mono fun _ h ↦ integral_congr_ae h
  obtain ⟨B,hB,hlocal⟩ := residual_energy_bound P π hπ D l
  have hlocal' : ∀ᵐ x ∂π, (∫ y, A (x,y)^2 ∂P x) ≤ B*w x :=
    heA.and hlocal |>.mono fun x hx ↦ hx.1.trans_le hx.2
  obtain ⟨R⟩ := Envelope.weighted_resolvent_data P π hπ hs herg e (holdingExcess_measurable P π D)
    (holdingExcess_finite P π D) a (residual_measurable P π D l) (residual_antisymmetric P π D l) ha
  choose b hb _ using fun j ↦ WeightedClock.exists_weighted_edge P π hs A (R.u j) w B hanti
    hlocal' (R.integrable j)
  let h := fun x ↦ -(∫ y, A (x,y) ∂P x)
  have hw : ∀ᵐ x ∂π, 1 ≤ w x := .of_forall fun x ↦ le_add_of_nonneg_right (e x).coe_nonneg
  have hdiv : ∀ᵐ x ∂π, (∫ y, A (x,y) ∂P x) = -h x := .of_forall fun _ ↦ (neg_neg _).symm
  have hrow (j : ℕ) : ∀ᵐ x ∂π, R.u j x - (∫ y, R.u j y ∂P x) =
      h x - (((Envelope.horizon j : ℝ)⁻¹)*w x) * R.u j x := by
    filter_upwards [R.row j,haA] with x hr hx
    simpa only [h,w,←hx,Envelope.rate] using hr
  have hboundary : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ Envelope.horizon j,
      |R.u j (ω k) / Real.sqrt (Envelope.horizon j)| < ε := by
    simpa only [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] using R.boundary
  have hdrift : ∀ᵐ x ∂π, ∀ᵐ ω ∂fixedStartLaw P x, ∀ ε > 0, ∀ᶠ j in atTop, ∀ k ≤ Envelope.horizon j,
      |(∑ i ∈ Finset.range k, (((Envelope.horizon j : ℝ)⁻¹) * w (ω i)) * R.u j (ω i)) /
        Real.sqrt (Envelope.horizon j)| < ε := by
    simpa only [mul_assoc,w,Envelope.rate] using R.drift
  have ht := Approximation.ae_fixedStart_weighted_residual_tail P π hπ hs A hanti Envelope.horizon
    Envelope.horizon_pos R.u b hb w h hw B hB hlocal' R.integrable R.budget hdiv hrow hboundary hdrift
  filter_upwards [ht,normalizedOccupation_rowEnergy_ae P π hπ a A hrep,
    dyadicTail_ae_congr P π hπ hrep] with x htx hn hx c hc
  apply (hx c).mp
  apply htx c
  intro t htc
  exact .of_forall fun j ↦
    ((hn (2^j) (Envelope.horizon_pos j)).symm ▸ hc j).trans htc.le

/-- The decoupled corrector field of the stationary KV construction is
subdiffusive, uniformly in time, in probability under almost every fixed
start. Its only assumptions are those on the original reversible chain. -/
theorem edge_current_quenched
    (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π)) (D : EdgeCurrent P π f v) :
    ∀ᵐ x ∂π, ∀ ε > (0:ℝ), Tendsto (fun n : ℕ ↦ (fixedStartLaw P x)
      {ω | ∃ k ≤ n, ε * Real.sqrt n ≤ |Approximation.edgeSum D.field k ω|}) atTop (𝓝 0) := by
  apply Closure.edge_current_quenched_of_occupation hπ D
  filter_upwards [ae_all_iff.mpr (residual_tail_from_occupation P π hπ hs herg D)] with x hx
  refine ⟨1,by norm_num,?_⟩
  intro l c _ h
  simpa only [one_mul] using hx l c h

end QuenchedKV.CorrectorSubdiffusion
end PartCorrectorSubdiffusion

section PartMainConclusion
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction InnerProductSpace

namespace QuenchedKV

universe u

/-- An actual stationary edge current takes its martingale functional limit to
the requested J1 step process as soon as its cumulative correction is
subdiffusive under fixed-start laws. -/
theorem EdgeCurrent_quenched_tests {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π)) {f : S → ℝ}
    (hm : Measurable f) (hf : MemLp f 2 π) {v : ℝ≥0}
    (D : Corrector.EdgeCurrent P π f v) (W : ProbabilityMeasure Path)
    (hWIP : ∀ᵐ x ∂π, TendstoInDistribution
      (fun n ω ↦ polygonal id n (fun i ↦ D.field (ω i,ω (i+1)) + f (ω i))) atTop
      (id : Path → Path) (fun _ ↦ fixedStartLaw P x) (W : Measure Path))
    (hcorrect : ∀ᵐ x ∂π, ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      (fixedStartLaw P x) {ω | ∃ k ≤ n, ε * Real.sqrt n ≤ |Approximation.edgeSum D.field k ω|})
      atTop (𝓝 0)) :
    ∀ᵐ x ∂π, ∀ F : CadlagPath →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, F (stepPath f n ω) ∂fixedStartLaw P x)
        atTop (𝓝 (∫ z, F (continuousToCadlag z) ∂(W : Measure Path))) := by
  let a (_n : ℕ) (ω : ℕ → S) (i : ℕ) := D.field (ω i,ω (i+1)) + f (ω i)
  apply Perturbation.fixedStart_grid_approximation_to_J1 P π herg hm hf W a hWIP
  filter_upwards [hcorrect] with x hx
  intro ε hε
  have hsmall : Tendsto (fun n : ℕ ↦ (fixedStartLaw P x).real {ω | ∃ k ≤ n,
      ε * Real.sqrt n ≤ |Approximation.edgeSum D.field k ω|}) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp (hx ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
  · exact fun n ↦ ENNReal.toReal_nonneg
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨k,hk,hlarge⟩
  refine ⟨k,hk,?_⟩
  have hid : partialSum f k ω - partialSum id k (a n ω) = -Approximation.edgeSum D.field k ω := by
    change (∑ i ∈ Finset.range k, f (ω i)) -
      (∑ i ∈ Finset.range k, (D.field (ω i,ω (i+1)) + f (ω i))) =
      -(∑ i ∈ Finset.range k, D.field (ω i,ω (i+1)))
    linarith [D.sum_decomposition ω k]
  rw [hid, abs_neg] at hlarge
  exact hlarge.le

/-- Construct the edge martingale from the stationary variance and remove its
corrector under fixed-start probability, leaving the martingale functional
central limit theorem as input. -/
theorem fixedStart_from_martingale_WIP {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π)) {f : S → ℝ} (hm : Measurable f)
    (hf : MemLp f 2 π) (hc : ∫ y, f y ∂π = 0) (v : ℝ≥0)
    (hv : Tendsto (fun n : ℕ ↦ variance
      (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw P π) / n) atTop (𝓝 (v : ℝ)))
    (hWIP : ∀ (d : S × S → ℝ), Measurable d → Integrable (fun z ↦ d z ^ 2) (π ⊗ₘ P) →
      (∀ᵐ x ∂π, ∫ y, d (x,y) ∂P x = 0) → (∫ z, d z ^ 2 ∂(π ⊗ₘ P) = v) →
      ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧
        ∀ᵐ x ∂π, TendstoInDistribution
          (fun n ω ↦ polygonal id n (fun i ↦ d (ω i,ω (i+1)))) atTop
          (id : Path → Path) (fun _ ↦ fixedStartLaw P x) (W : Measure Path)) :
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v W ∧
      ∀ᵐ x ∂π, ∀ F : CadlagPath →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, F (stepPath f n ω) ∂fixedStartLaw P x)
          atTop (𝓝 (∫ z, F (continuousToCadlag z) ∂(W : Measure Path))) := by
  obtain ⟨D⟩ := Corrector.stationary_edge_current P π hπ hs f hm hf hc 1 hv
  let d (z : S × S) := D.field z + f z.1
  have hd : Measurable d := D.measurable_field.add (hm.comp measurable_fst)
  obtain ⟨W,hW,hlim⟩ := hWIP d hd D.memLp_increment.integrable_sq D.row_increment D.increment_sq
  exact ⟨W,hW,EdgeCurrent_quenched_tests P π herg hm hf D W hlim
    (CorrectorSubdiffusion.edge_current_quenched P π hπ hs herg D)⟩

/-- An arbitrary L² representative has the same conditional path limit. The
stationarity marginal and the sign of the finite variance limit are derived
from detailed balance and convergence of variances, respectively. -/
theorem inDistribution_of_target {S : Type u} [MeasurableSpace S]
    (hKV : QuenchedFCLTTarget.{u})
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic ErgodicTheory.shift (pathLaw P π)) (f : S → ℝ) (hf : MemLp f 2 π)
    (hc : ∫ y, f y ∂π = 0) (v : ℝ)
    (hv : Tendsto (fun n : ℕ ↦ variance
      (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw P π) / n) atTop (𝓝 v)) :
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v.toNNReal W ∧
      ∀ᵐ x ∂π, TendstoInDistribution (stepPath f) atTop continuousToCadlag
        (fun _ ↦ fixedStartLaw P x) (W : Measure Path) := by
  have hπ : P ∘ₘ π = π := by
    calc
      _ = (π ⊗ₘ P).snd := (Measure.snd_compProd π P).symm
      _ = ((π ⊗ₘ P).map Prod.swap).snd := congrArg Measure.snd hs.symm
      _ = π := by rw [Measure.snd_map_swap, Measure.fst_compProd]
  let g := hf.aestronglyMeasurable.mk f
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[π] g := hf.aestronglyMeasurable.ae_eq_mk
  have hpath : ∀ᵐ ω ∂pathLaw P π, ∀ k, f (ω k) = g (ω k) :=
    ae_all_iff.mpr fun k ↦ (PathKernel.coord_preserves P π hπ k).quasiMeasurePreserving.ae hfg
  have hvar (n : ℕ) :
      variance (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw P π) =
      variance (fun ω ↦ partialSum g n (fun i ↦ ω (i+1))) (pathLaw P π) := by
    apply variance_congr
    filter_upwards [hpath] with ω hω
    simp only [partialSum, hω]
  have hvnonneg : 0 ≤ v := ge_of_tendsto hv (.of_forall fun n ↦
    div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
  simp_rw [hvar] at hv
  obtain ⟨W,hW,htest⟩ := hKV S P π g v.toNNReal hπ hs herg hgm (MemLp.ae_eq hfg hf)
    ((integral_congr_ae hfg).symm.trans hc) (by simpa only [Real.coe_toNNReal v hvnonneg] using hv)
  refine ⟨W,hW,?_⟩
  filter_upwards [htest, ErgodicTheory.trajectory_disintegration (historyKernel P) π hpath]
    with x hx heq
  apply ((j1_test_iff_path_convergence P g hgm x W).mp hx).congr _ Filter.EventuallyEq.rfl
  intro n
  filter_upwards [heq] with ω hω
  apply Subtype.ext
  funext t
  simp only [stepPath, stepRaw, hω]

end QuenchedKV

/-- The fixed-start Kipnis–Varadhan functional central limit theorem in the
genuine Skorokhod J1 topology on the right-continuous partial-sum paths. -/
theorem fixedStartKipnisVaradhan.{u} : FixedStartKVTarget.QuenchedFCLTTarget.{u} := by
  intro S _ P _ π _ f v hπ hs herg hm hf hcenter hv
  apply QuenchedKV.fixedStart_from_martingale_WIP P π hπ hs herg hm hf hcenter v hv
  intro d hd hd2 hc hvar
  exact QuenchedKV.fixedStart_martingale_WIP P π hπ herg d hd hd2 hc v hvar

/-- The distributional formulation assumes detailed balance and a centered L²
observable with a finite real asymptotic variance. It applies to every choice
of representative of the L² observable. -/
theorem fixedStartKipnisVaradhanInDistribution.{u} {S : Type u} [MeasurableSpace S]
 (P : Kernel S S) [IsMarkovKernel P] (π : Measure S)
    [IsProbabilityMeasure π] (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic QuenchedKV.ErgodicTheory.shift (pathLaw P π))
    (f : S → ℝ) (hf : MemLp f 2 π) (hc : ∫ y, f y ∂π = 0) (v : ℝ)
    (hv : Tendsto (fun n : ℕ ↦ variance
      (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw P π) / n) atTop (𝓝 v)) :
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw v.toNNReal W ∧
      ∀ᵐ x ∂π, TendstoInDistribution (stepPath f) atTop continuousToCadlag
        (fun _ ↦ fixedStartLaw P x) (W : Measure Path) :=
  QuenchedKV.inDistribution_of_target fixedStartKipnisVaradhan P π hs herg f hf hc v hv
end PartMainConclusion

section PartConjectureTen
open Filter Finset MeasureTheory ProbabilityTheory FixedStartKVTarget
open scoped BigOperators Topology InnerProductSpace BoundedContinuousFunction ENNReal

namespace QuenchedKV.ConjectureTen

/-- Finite stationary covariance sums give the exact Cesàro variance identity,
without reversibility, positivity of lag covariances, or an absolute-sum assumption. -/
theorem norm_sq_sum_stationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : ℕ → H) (c : ℕ → ℝ) (hlag : ∀ i j, ⟪Y i,Y (i+j)⟫_ℝ = c j) (n : ℕ) :
    ‖∑ i ∈ range n, Y i‖^2 = 2 * (∑ m ∈ range n, ∑ j ∈ range (m+1), c j) - n * c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hself : ‖Y n‖^2 = c 0 := by simpa only [Nat.add_zero,real_inner_self_eq_norm_sq] using hlag n 0
    have hcross : ⟪∑ i ∈ range n, Y i,Y n⟫_ℝ = ∑ j ∈ range n, c (j+1) := by
      rw [sum_inner]
      calc
        (∑ i ∈ range n, ⟪Y i,Y n⟫_ℝ) = ∑ i ∈ range n, c ((n-1-i)+1) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hlt := mem_range.mp hi
          simpa only [show i+((n-1-i)+1)=n by omega] using hlag i ((n-1-i)+1)
        _ = _ := Finset.sum_range_reflect (fun i ↦ c (i+1)) n
    rw [Finset.sum_range_succ Y, norm_add_sq_real, ih, hcross, hself,
      Finset.sum_range_succ (fun m ↦ ∑ j ∈ range (m+1), c j), Finset.sum_range_succ' c n,
      Nat.cast_succ]
    ring

variable {S : Type*} [MeasurableSpace S]

/-- The literal integral in condition (14) of Barrera, Peligrad and Peligrad,
*On the functional CLT for stationary Markov chains started at a point* (2016),
Conjecture 10, arXiv:1503.05532. The index set includes both zero and m. -/
noncomputable def covariancePartial (P : Kernel S S) (π : Measure S) (f : S → ℝ) (m : ℕ) : ℝ :=
  ∫ x, f x * (∑ j ∈ range (m+1), ∫ y, f y ∂(P ^ j) x) ∂π

/-- The true transition-kernel lag product. For centered data it is the stationary covariance. -/
noncomputable def lagCovariance (P : Kernel S S) (π : Measure S) (f : S → ℝ) (j : ℕ) : ℝ :=
  ∫ x, f x * (∫ y, f y ∂(P ^ j) x) ∂π

private theorem transition_power_version (P : Kernel S S) [IsMarkovKernel P] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π) {f : S → ℝ} (hf : MemLp f 2 π) (j : ℕ) :
    (((KernelOperator.markov P π hπ)^j) (hf.toLp f) : S → ℝ) =ᵐ[π]
      fun x ↦ ∫ y, f y ∂(P^j) x := by
  let u := hf.toLp f
  let M := KernelOperator.markov P π hπ
  have hp : ((M ^ j) u) = (M.toLinearMap ^ j) u := DFunLike.congr_fun (ContinuousLinearMap.toLinearMap_pow M j) u
  have hu : ∀ᵐ x ∂π, ∀ᵐ y ∂(P^j) x, u y = f y := by
    apply Measure.ae_ae_of_ae_comp
    rw [OccupationLimit.power_invariant P π hπ j]
    exact hf.coeFn_toLp
  change ((M^j) u : S → ℝ) =ᵐ[π] _
  rw [hp]
  apply (OccupationLimit.markov_power_ae P π hπ j u).trans
  filter_upwards [hu] with x hx using integral_congr_ae hx

theorem lagCovariance_eq_inner (P : Kernel S S) [IsMarkovKernel P] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π) {f : S → ℝ} (hf : MemLp f 2 π) (j : ℕ) :
    lagCovariance P π f j = ⟪hf.toLp f, ((KernelOperator.markov P π hπ)^j) (hf.toLp f)⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,transition_power_version P π hπ hf j] with x hx hj
  simp [hx,hj, mul_comm]

theorem covariancePartial_eq_sum (P : Kernel S S) [IsMarkovKernel P] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π) {f : S → ℝ} (hf : MemLp f 2 π) (m : ℕ) :
    covariancePartial P π f m = ∑ j ∈ range (m+1), lagCovariance P π f j := by
  unfold covariancePartial lagCovariance
  simp only [Finset.mul_sum]
  apply integral_finsetSum
  intro j _
  have hi := hf.integrable_mul (Lp.memLp (((KernelOperator.markov P π hπ)^j) (hf.toLp f)))
  apply hi.congr
  filter_upwards [transition_power_version P π hπ hf j] with x hx
  exact congrArg (f x * ·) hx

theorem lagCovariance_zero (P : Kernel S S) (π : Measure S) (f : S → ℝ) (hm : Measurable f) :
    lagCovariance P π f 0 = ∫ x, (f x)^2 ∂π := by
  simp only [lagCovariance,pow_zero]
  apply integral_congr_ae
  filter_upwards with x
  change f x * (∫ y, f y ∂Kernel.id x) = _
  rw [Kernel.id_apply,integral_dirac' f x hm.stronglyMeasurable,pow_two]

/-- Each lag integral in (14) equals the covariance at the same lag on the actual
stationary trajectory, at any initial time. -/
theorem stationary_path_lag
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : P ∘ₘ π = π) {f : S → ℝ} (hf : MemLp f 2 π) (i j : ℕ) :
    (∫ ω : ℕ → S, f (ω i) * f (ω (i+j)) ∂pathLaw P π) = lagCovariance P π f j := by
  have h (k : ℕ) := (PathKernel.coord_preserves P π hπ k).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  rw [lagCovariance_eq_inner P π hπ hf, ← PathKernel.lag_inner P π hπ (hf.toLp f) (hf.toLp f) i j]
  exact integral_congr_ae ((h i).mul (h (i+j))).symm

/-- Exact (un-normalized) variance for the sums from times 1 through n of the conjecture. -/
theorem stationary_variance_cesaro_identity
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : P ∘ₘ π = π) (f : S → ℝ) (hm : Measurable f) (hf : MemLp f 2 π)
    (hc : ∫ x, f x ∂π = 0) (n : ℕ) :
    variance (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw P π) =
      2 * (∑ m ∈ range n, covariancePartial P π f m) - n * (∫ x, (f x)^2 ∂π) := by
  let X : ℕ → (ℕ → S) → S := fun i ω ↦ ω (i+1)
  let u := hf.toLp f
  have hX (i : ℕ) : MeasurePreserving (X i) (pathLaw P π) π := PathKernel.coord_preserves P π hπ (i+1)
  let Y := Corrector.observation hX u
  have hl (i j : ℕ) : ⟪Y i, Y (i+j)⟫_ℝ = lagCovariance P π f j := by
    rw [lagCovariance_eq_inner P π hπ hf j]
    exact (Corrector.observation_lag hX u i (i+j)).trans (by
      simpa only [X,Nat.add_right_comm i j 1] using PathKernel.lag_inner P π hπ u u (i+1) j)
  have h := norm_sq_sum_stationary Y (lagCovariance P π f) hl n
  simp only [← covariancePartial_eq_sum P π hπ hf, lagCovariance_zero P π f hm] at h
  exact (Corrector.variance_observation_sum hX f hm hf hc n).trans h

/-- Convergence of the signed scalar series in BPP (14) implies a finite,
nonnegative limit of the variance per unit time. -/
theorem variance_limit_of_condition14
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : P ∘ₘ π = π) (f : S → ℝ) (hm : Measurable f) (hf : MemLp f 2 π)
    (hc : ∫ x, f x ∂π = 0) {A : ℝ} (h14 : Tendsto (covariancePartial P π f) atTop (𝓝 A)) :
    0 ≤ 2*A - (∫ x, (f x)^2 ∂π) ∧ Tendsto (fun n : ℕ ↦
      variance (fun ω ↦ partialSum f n (fun i ↦ ω (i+1))) (pathLaw P π) / n) atTop
        (𝓝 (2*A - (∫ x, (f x)^2 ∂π))) := by
  have hces : Tendsto (fun n : ℕ ↦ (2:ℝ) * ((n:ℝ)⁻¹ * ∑ m ∈ range n, covariancePartial P π f m) -
        (∫ x, (f x)^2 ∂π)) atTop (𝓝 (2*A - (∫ x, (f x)^2 ∂π))) :=
    ((tendsto_const_nhds (x := (2:ℝ))).mul h14.cesaro).sub_const _
  have hv : Tendsto (fun n : ℕ ↦ variance (fun ω ↦ partialSum f n (fun i ↦ ω (i+1)))
      (pathLaw P π) / n) atTop (𝓝 (2*A - (∫ x, (f x)^2 ∂π))) := by
    apply hces.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [stationary_variance_cesaro_identity P π hπ f hm hf hc n]
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact ⟨ge_of_tendsto' hv (fun n ↦ div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)),hv⟩

universe u in
/-- BPP's (14) entails the complete fixed-start functional CLT (4) by the
finite-variance theorem, with the explicit variance and Skorokhod J1 convergence. -/
theorem conjecture10_of_quenchedFCLT (hKV : QuenchedFCLTTarget.{u})
    (T : Type u) [MeasurableSpace T]
    (P : Kernel T T) [IsMarkovKernel P] (π : Measure T) [IsProbabilityMeasure π]
    (f : T → ℝ) (hπ : P ∘ₘ π = π) (hs : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P)
    (herg : Ergodic (fun ω : ℕ → T ↦ fun i ↦ ω (i+1)) (pathLaw P π))
    (hm : Measurable f) (hf : MemLp f 2 π) (hc : ∫ x, f x ∂π = 0)
    {A : ℝ} (h14 : Tendsto (covariancePartial P π f) atTop (𝓝 A)) :
    0 ≤ 2*A - (∫ x, (f x)^2 ∂π) ∧
    ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw (2*A - (∫ x, (f x)^2 ∂π)).toNNReal W ∧
      ∀ᵐ x ∂π, TendstoInDistribution (stepPath f) atTop continuousToCadlag
        (fun _ ↦ fixedStartLaw P x) (W : Measure Path) := by
  obtain ⟨hn,hv⟩ := variance_limit_of_condition14 P π hπ f hm hf hc h14
  let v := (2*A - (∫ x, (f x)^2 ∂π)).toNNReal
  have hv' : (v : ℝ) = 2*A - (∫ x, (f x)^2 ∂π) := Real.coe_toNNReal _ hn
  obtain ⟨W,hW,hlim⟩ := hKV T P π f v hπ hs herg hm hf hc (hv'.symm ▸ hv)
  refine ⟨hn,W,hW,?_⟩
  filter_upwards [hlim] with x hx
  exact (j1_test_iff_path_convergence P f hm x W).mp hx

end QuenchedKV.ConjectureTen
end PartConjectureTen

section PartPublishedConjecture
open MeasureTheory ProbabilityTheory Filter FixedStartKVTarget
open scoped Topology ENNReal NNReal BigOperators

/-- Conjecture 10 of Barrera, C. Peligrad and M. Peligrad (2016), with their
condition (14) written as convergence of the integral of f times the partial
sum of its iterated transition averages. The variance of the scaled Wiener law
is 2A - ∫f². The initial state may be selected in one set of full measure. -/
theorem barreraPeligradPeligradConjecture10.{u}
    {S : Type u} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (π : Measure S) [IsProbabilityMeasure π]
    (hrev : P.IsReversible π)
    (herg : Ergodic (fun ω : ℕ → S ↦ fun i ↦ ω (i+1)) (pathLaw P π))
    (f : S → ℝ) (hm : Measurable f) (hf : MemLp f 2 π) (hc : ∫ x, f x ∂π = 0)
    {A : ℝ} (h14 : Tendsto (fun m : ℕ ↦ ∫ x, f x *
      (∑ j ∈ Finset.range (m+1), ∫ y, f y ∂(P^j) x) ∂π) atTop (𝓝 A)) :
    0 ≤ 2*A - (∫ x, (f x)^2 ∂π) ∧
      ∃ W : ProbabilityMeasure Path, IsScaledWienerLaw (2*A - (∫ x, (f x)^2 ∂π)).toNNReal W ∧
        ∀ᵐ x ∂π, TendstoInDistribution (stepPath f) atTop continuousToCadlag
          (fun _ ↦ fixedStartLaw P x) (W : Measure Path) :=
  QuenchedKV.ConjectureTen.conjecture10_of_quenchedFCLT fixedStartKipnisVaradhan S P π f
    hrev.invariant (QuenchedKV.KernelOperator.swap_invariant P π hrev) herg hm hf hc h14
end PartPublishedConjecture

#print axioms fixedStartKipnisVaradhan
#print axioms fixedStartKipnisVaradhanInDistribution
#print axioms barreraPeligradPeligradConjecture10
