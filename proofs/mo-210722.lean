import OMAStatements.S_mo_210722

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_210722_Proof

open OMA.S_mo_210722

/-! ### Helper lemmas in `E m := Fin (m + 1) → ℝ` -/

private abbrev E (m : ℕ) := Fin (m + 1) → ℝ

private def IsConvexPolytopeE {m : ℕ} (P : Set (E m)) : Prop :=
  ∃ s : Finset (E m), P = convexHull ℝ (s : Set (E m))

private def IsPolytopeE {m : ℕ} (K : Set (E m)) : Prop :=
  ∃ F : Finset (Finset (E m)), K = ⋃ s ∈ F, convexHull ℝ (s : Set (E m))

/-- Closed ball in `Fin n → ℝ` as a product of closed intervals. -/
private lemma closedBall_eq_pi_Icc {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r = Set.univ.pi (fun i => Set.Icc (x i - r) (x i + r)) := by
  ext y
  simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, abs_le, Set.mem_pi,
    Set.mem_univ, forall_true_left, Set.mem_Icc]
  constructor <;> intro h i
  · have hi := h i; constructor <;> linarith
  · have hi := h i; constructor <;> linarith

/-- Open ball in `Fin n → ℝ` as a product of open intervals. -/
private lemma ball_eq_pi_Ioo {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.ball x r = Set.univ.pi (fun i => Set.Ioo (x i - r) (x i + r)) := by
  ext y
  simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq, abs_lt, Set.mem_pi,
    Set.mem_univ, forall_true_left, Set.mem_Ioo]
  constructor <;> intro h i
  · have hi := h i; constructor <;> linarith
  · have hi := h i; constructor <;> linarith

/-- Volume of an open ball in `Fin n → ℝ`. -/
private lemma volume_ball_pi {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = (ENNReal.ofReal (2 * r)) ^ n := by
  rw [ball_eq_pi_Ioo x hr, volume_pi_pi]
  have hsub : ∀ i : Fin n, x i + r - (x i - r) = 2 * r := fun i => by ring
  simp [Real.volume_Ioo, hsub]

/-- Volume of a closed ball in `Fin n → ℝ`. -/
private lemma volume_closedBall_pi {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = (ENNReal.ofReal (2 * r)) ^ n := by
  rw [closedBall_eq_pi_Icc x hr, volume_pi_pi]
  have hsub : ∀ i : Fin n, x i + r - (x i - r) = 2 * r := fun i => by ring
  simp [Real.volume_Icc, hsub]

/-- Every closed cube `closedBall x r` (`r ≥ 0`) in `Fin (m + 1) → ℝ` is a convex polytope. -/
private lemma isConvexPolytopeE_closedBall {m : ℕ} (x : E m) {r : ℝ} (hr : 0 ≤ r) :
    IsConvexPolytopeE (Metric.closedBall x r) := by
  let corner : (Fin (m + 1) → Bool) → E m := fun σ i => if σ i then x i + r else x i - r
  let V : Finset (E m) := Finset.univ.image corner
  refine ⟨V, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rcases hr.eq_or_lt with rfl | hrpos
    · rw [Metric.closedBall_zero] at hy
      rw [hy]
      apply subset_convexHull ℝ (V : Set (E m))
      simp only [Finset.mem_coe, V, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun _ => true, ?_⟩
      ext i; simp [corner]
    · let t : Fin (m + 1) → ℝ := fun i => (y i - (x i - r)) / (2 * r)
      have ht0 : ∀ i, 0 ≤ t i := by
        intro i
        have hi : x i - r ≤ y i := by
          rw [closedBall_eq_pi_Icc x hr] at hy
          exact (hy i (Set.mem_univ i)).1
        exact div_nonneg (by linarith) (by linarith)
      have ht1 : ∀ i, t i ≤ 1 := by
        intro i
        have hi : y i ≤ x i + r := by
          rw [closedBall_eq_pi_Icc x hr] at hy
          exact (hy i (Set.mem_univ i)).2
        rw [div_le_one (by linarith)]
        linarith
      let w : (Fin (m + 1) → Bool) → ℝ := fun σ => ∏ i : Fin (m + 1), if σ i then t i else 1 - t i
      have hw0 : ∀ σ ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)), 0 ≤ w σ := by
        intro σ _
        apply Finset.prod_nonneg
        intro i _
        split_ifs
        · exact ht0 i
        · linarith [ht1 i]
      have hwsum : ∑ σ : Fin (m + 1) → Bool, w σ = 1 := by
        have h := (Fintype.prod_sum (fun (i : Fin (m + 1)) (b : Bool) =>
          if b then t i else 1 - t i)).symm
        simp only [w]
        rw [h]
        apply Finset.prod_eq_one
        intro i _
        simp
      have hy_eq : Finset.univ.centerMass w corner = y := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hcoord : ∀ σ : Fin (m + 1) → Bool,
            w σ * corner σ j =
              ∏ i : Fin (m + 1),
                (if i = j then
                  (if σ i then t i * (x i + r) else (1 - t i) * (x i - r))
                 else
                  (if σ i then t i else 1 - t i)) := by
          intro σ
          simp only [w]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest :
              ∏ i ∈ Finset.univ.erase j,
                (if i = j then
                  (if σ i then t i * (x i + r) else (1 - t i) * (x i - r))
                 else
                  (if σ i then t i else 1 - t i)) =
              ∏ i ∈ Finset.univ.erase j, (if σ i then t i else 1 - t i) := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [if_neg (Finset.ne_of_mem_erase hi)]
          rw [hrest, if_pos rfl]
          cases hσ : σ j <;> simp [corner, hσ] <;> ring
        simp_rw [hcoord]
        rw [← Fintype.prod_sum (fun (i : Fin (m + 1)) (b : Bool) =>
          if i = j then
            (if b then t i * (x i + r) else (1 - t i) * (x i - r))
          else
            (if b then t i else 1 - t i))]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ∏ i ∈ Finset.univ.erase j,
            ∑ b : Bool,
              (if i = j then
                (if b then t i * (x i + r) else (1 - t i) * (x i - r))
              else
                (if b then t i else 1 - t i)) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          simp [Finset.ne_of_mem_erase hi]
        rw [h1, mul_one]
        simp only [↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, t]
        have h2r : (2 * r : ℝ) ≠ 0 := by linarith
        field_simp [h2r]
        ring
      rw [← hy_eq]
      exact Finset.centerMass_mem_convexHull _ hw0 (by rw [hwsum]; norm_num) (fun σ _ => by
        simp only [Finset.mem_coe, V, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨σ, rfl⟩)
  · refine convexHull_min ?_ (convex_closedBall x r)
    intro y hy
    simp only [Finset.mem_coe, V, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨σ, rfl⟩
    rw [closedBall_eq_pi_Icc x hr]
    intro i _
    cases hσ : σ i <;> simp [corner, hσ] <;> linarith

/-- Upper bound on the `m`-dimensional Hausdorff measure of the boundary of a closed cube. -/
private lemma hausdorffMeasure_frontier_closedBall_le {m : ℕ} (x : E m) {r : ℝ} (hr : 0 ≤ r) :
    μH[(m : ℝ)] (frontier (Metric.closedBall x r)) ≤
      (2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) * (ENNReal.ofReal r) ^ m := by
  let face : Fin (m + 1) → Bool → (Fin m → ℝ) → E m :=
    fun k b v => k.insertNth (if b then x k + r else x k - r) (fun j => x (k.succAbove j) + v j)
  have hfront : frontier (Metric.closedBall x r) ⊆
      ⋃ (k : Fin (m + 1)) (b : Bool), face k b '' Metric.closedBall (0 : Fin m → ℝ) r := by
    intro y hy
    have hcl : y ∈ Metric.closedBall x r := by
      have := hy.1
      rwa [isClosed_closedBall.closure_eq] at this
    have hnotball : y ∉ Metric.ball x r := fun h => hy.2 (ball_subset_interior_closedBall h)
    have hdist : dist y x = r := by
      have h1 : dist y x ≤ r := Metric.mem_closedBall.mp hcl
      have h2 : ¬ dist y x < r := by simpa [Metric.mem_ball] using hnotball
      exact le_antisymm h1 (not_lt.mp h2)
    have hex : ∃ k : Fin (m + 1), |y k - x k| = r := by
      have hle : ∀ i, |y i - x i| ≤ r := by
        intro i
        have := (dist_pi_le_iff hr).mp (le_of_eq hdist) i
        simpa [Real.dist_eq] using this
      by_contra hall
      push Not at hall
      have hlt : ∀ i, |y i - x i| < r := fun i => lt_of_le_of_ne (hle i) (hall i)
      rcases hr.eq_or_lt with rfl | hrpos
      · exact absurd (hlt 0) (not_lt_of_ge (abs_nonneg _))
      · have : dist y x < r := (dist_pi_lt_iff hrpos).mpr (fun i => by simpa [Real.dist_eq] using hlt i)
        linarith
    rcases hex with ⟨k, hk⟩
    have hcases : y k = x k + r ∨ y k = x k - r := by
      rcases (abs_eq hr).mp hk with h | h
      · left; linarith
      · right; linarith
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ?_⟩
    let v : Fin m → ℝ := fun j => y (k.succAbove j) - x (k.succAbove j)
    have hv : v ∈ Metric.closedBall (0 : Fin m → ℝ) r := by
      rw [Metric.mem_closedBall, dist_pi_le_iff hr]
      intro j
      have hj := (dist_pi_le_iff hr).mp (le_of_eq hdist) (k.succAbove j)
      simpa [v, Real.dist_eq] using hj
    rcases hcases with hpos | hneg
    · refine ⟨true, v, hv, ?_⟩
      ext i
      refine Fin.succAboveCases k ?_ ?_ i
      · simp [face, hpos]
      · intro j; simp [face, v]
    · refine ⟨false, v, hv, ?_⟩
      ext i
      refine Fin.succAboveCases k ?_ ?_ i
      · simp [face, hneg]
      · intro j; simp [face, v]
  have hlip : ∀ (k : Fin (m + 1)) (b : Bool), LipschitzWith 1 (face k b) := by
    intro k b
    rw [lipschitzWith_iff_dist_le_mul]
    intro v₁ v₂
    simp only [NNReal.coe_one, one_mul]
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    refine Fin.succAboveCases k ?_ ?_ i
    · simp [face]
    · intro j
      simp only [face, Fin.insertNth_apply_succAbove, dist_add_left]
      exact dist_le_pi_dist v₁ v₂ j
  have hvol : μH[(m : ℝ)] (Metric.closedBall (0 : Fin m → ℝ) r) = (ENNReal.ofReal (2 * r)) ^ m := by
    have hpi := @hausdorffMeasure_pi_real (Fin m) _
    simp only [Fintype.card_fin] at hpi
    rw [hpi, volume_closedBall_pi 0 hr]
  have hface_le : ∀ (k : Fin (m + 1)) (b : Bool),
      μH[(m : ℝ)] (face k b '' Metric.closedBall (0 : Fin m → ℝ) r) ≤ (ENNReal.ofReal (2 * r)) ^ m := by
    intro k b
    have h := (hlip k b).hausdorffMeasure_image_le (Nat.cast_nonneg m) (Metric.closedBall (0 : Fin m → ℝ) r)
    rw [hvol] at h
    simpa using h
  calc μH[(m : ℝ)] (frontier (Metric.closedBall x r))
      ≤ μH[(m : ℝ)] (⋃ (k : Fin (m + 1)) (b : Bool), face k b '' Metric.closedBall (0 : Fin m → ℝ) r) :=
        measure_mono hfront
    _ ≤ ∑ k : Fin (m + 1), ∑ b : Bool,
          μH[(m : ℝ)] (face k b '' Metric.closedBall (0 : Fin m → ℝ) r) := by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun k _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin (m + 1), ∑ _b : Bool, (ENNReal.ofReal (2 * r)) ^ m := by
        exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => hface_le k b
    _ = (2 * ((m + 1 : ℕ) : ENNReal)) * (ENNReal.ofReal (2 * r)) ^ m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ = (2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) * (ENNReal.ofReal r) ^ m := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
        have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
        rw [h2]
        ring

/-- Discrete switching lemma: if `P 0` holds and `¬ P (Fin.last n)` holds, there is `k : Fin n`
    where `P k.castSucc` holds and `¬ P k.succ`. -/
private lemma exists_switch {n : ℕ} (P : Fin (n + 1) → Prop) (h0 : P 0) (hlast : ¬ P (Fin.last n)) :
    ∃ k : Fin n, P k.castSucc ∧ ¬ P k.succ := by
  induction n with
  | zero =>
    exact absurd h0 hlast
  | succ n ih =>
    by_cases h1 : P (Fin.last n).castSucc
    · exact ⟨Fin.last n, h1, hlast⟩
    · rcases ih (fun j => P j.castSucc) h0 h1 with ⟨k, hk1, hk2⟩
      exact ⟨k.castSucc, hk1, hk2⟩

/-- Relative isoperimetric inequality in an open cube `Metric.ball x r` in `Fin (m + 1) → ℝ`. -/
private lemma rel_isoperimetric_cube {m : ℕ} {U : Set (E m)} (hU : IsOpen U)
    (x : E m) {r : ℝ} (hr : 0 < r)
    (hvol : volume (U ∩ Metric.ball x r) = (2 : ENNReal)⁻¹ * volume (Metric.ball x r)) :
    (ENNReal.ofReal (2 * r)) ^ m ≤ 4 * ((m + 1 : ℕ) : ENNReal) * μH[(m : ℝ)] (frontier U ∩ Metric.ball x r) := by
  set Q : Set (E m) := Metric.ball x r
  set A : Set (E m) := U ∩ Q
  set B : Set (E m) := Q \ U
  have hQeq : Q = Set.univ.pi (fun i => Set.Ioo (x i - r) (x i + r)) := ball_eq_pi_Ioo x hr
  have hQvol : volume Q = (ENNReal.ofReal (2 * r)) ^ (m + 1) := volume_ball_pi x hr
  have hQfin : volume Q ≠ ⊤ := by
    rw [hQvol]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hQpos : 0 < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith)
  have hAvol : volume A = (2 : ENNReal)⁻¹ * volume Q := hvol
  have hBvol : volume B = (2 : ENNReal)⁻¹ * volume Q := by
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB => hzB.2 hzA.1
    have hunion : A ∪ B = Q := by
      ext z; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hmeasB : MeasurableSet B := isOpen_ball.measurableSet.diff hU.measurableSet
    have hsum : volume A + volume B = volume Q := by
      rw [← measure_union hdisj hmeasB, hunion]
    have hhalf : (2 : ENNReal)⁻¹ * volume Q + (2 : ENNReal)⁻¹ * volume Q = volume Q := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    rw [hAvol] at hsum
    have hne : (2 : ENNReal)⁻¹ * volume Q ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hQfin
    exact (ENNReal.add_right_inj hne).mp (hsum.trans hhalf.symm)
  -- Coordinate projection dropping coordinate k
  let π : Fin (m + 1) → E m → (Fin m → ℝ) := fun k v j => v (k.succAbove j)
  let T : Fin (m + 1) → Set (Fin m → ℝ) := fun k => π k '' (frontier U ∩ Q)
  -- Path γ k p q = (q_0, ..., q_{k-1}, p_k, ..., p_m)
  let γ : Fin (m + 2) → E m → E m → E m :=
    fun k p q i => if (i : ℕ) < (k : ℕ) then q i else p i
  -- Key inclusion: A ×ˢ B ⊆ ⋃ k, {(p, q) ∈ Q ×ˢ Q | π k (γ k.castSucc p q) ∈ T k}
  have hinc : A ×ˢ B ⊆ ⋃ k : Fin (m + 1),
      {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    have hγ0 : γ 0 p q = p := by ext i; simp [γ]
    have hγlast : γ (Fin.last (m + 1)) p q = q := by
      ext i; simp [γ, i.isLt]
    have h0 : γ 0 p q ∈ U := by rw [hγ0]; exact hp.1
    have hlast : γ (Fin.last (m + 1)) p q ∉ U := by rw [hγlast]; exact hq.2
    rcases exists_switch (fun k => γ k p q ∈ U) h0 hlast with ⟨k, hk1, hk2⟩
    refine Set.mem_iUnion.mpr ⟨k, ⟨⟨hp.2, hq.1⟩, ?_⟩⟩
    let a : E m := γ k.castSucc p q
    let b : E m := γ k.succ p q
    let f : ℝ → E m := fun t => Function.update a k ((1 - t) * a k + t * b k)
    have hfcont : Continuous f := by
      apply continuous_pi
      intro i
      by_cases hi : i = k
      · subst hi
        simp only [f, Function.update_self]
        fun_prop
      · simp only [f, Function.update_of_ne hi]
        exact continuous_const
    have hfQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Q := by
      intro t ht
      rw [hQeq]
      intro i _
      have hpQ : p i ∈ Set.Ioo (x i - r) (x i + r) := by
        have hp' : p ∈ Q := hp.2
        rw [hQeq] at hp'; exact hp' i (Set.mem_univ i)
      have hqQ : q i ∈ Set.Ioo (x i - r) (x i + r) := by
        have hq' : q ∈ Q := hq.1
        rw [hQeq] at hq'; exact hq' i (Set.mem_univ i)
      by_cases hi : i = k
      · subst hi
        simp only [f, Function.update_self]
        have haQ : a i ∈ Set.Ioo (x i - r) (x i + r) := by
          simp only [a, γ]; split_ifs <;> assumption
        have hbQ : b i ∈ Set.Ioo (x i - r) (x i + r) := by
          simp only [b, γ]; split_ifs <;> assumption
        exact convex_Ioo (x i - r) (x i + r) haQ hbQ (by linarith [ht.2]) ht.1 (by ring)
      · simp only [f, Function.update_of_ne hi, a, γ]
        split_ifs <;> assumption
    have hf0 : f 0 = a := by ext i; by_cases hi : i = k <;> simp [f, hi]
    have hf1 : f 1 = b := by
      ext i
      by_cases hi : i = k
      · subst hi; simp [f]
      · simp only [f, Function.update_of_ne hi, a, b, γ]
        have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ)) ↔ ((i : ℕ) < (k : ℕ) + 1) := by omega
        simp [hiff]
    have hex_front : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ frontier U := by
      by_contra hno
      push Not at hno
      have hconn : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image f hfcont.continuousOn
      have hcov : f '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ (closure U)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases hmem : f t ∈ closure U
        · left
          by_contra hnotU
          exact hno t ht ⟨hmem, by rwa [hU.interior_eq]⟩
        · exact Or.inr hmem
      have hdisj : Disjoint U (closure U)ᶜ :=
        Set.disjoint_left.mpr fun z hz hzc => hzc (subset_closure hz)
      have hsub := hconn.subset_or_subset hU isClosed_closure.isOpen_compl hdisj hcov
      rcases hsub with hL | hR
      · have : b ∈ U := hL ⟨1, ⟨zero_le_one, le_rfl⟩, hf1⟩
        exact hk2 this
      · have : a ∈ (closure U)ᶜ := hR ⟨0, ⟨le_rfl, zero_le_one⟩, hf0⟩
        exact this (subset_closure hk1)
    rcases hex_front with ⟨t, ht, hft⟩
    refine ⟨f t, ⟨hft, hfQ t ht⟩, ?_⟩
    ext j
    simp only [π, f, Function.update_of_ne (k.succAbove_ne j), a]
  -- Now take product measure volume.prod volume on both sides
  have hprod_le : (volume.prod volume) (A ×ˢ B) ≤
      ∑ k : Fin (m + 1), (volume.prod volume)
        {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} := by
    calc (volume.prod volume) (A ×ˢ B)
        ≤ (volume.prod volume) (⋃ k : Fin (m + 1),
            {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k}) :=
          measure_mono hinc
      _ ≤ ∑ k : Fin (m + 1), (volume.prod volume)
            {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} :=
          measure_iUnion_fintype_le _ _
  -- Bound each term using the coordinate-swapping involution + piFinSuccAbove
  have hterm : ∀ k : Fin (m + 1),
      (volume.prod volume)
        {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} ≤
      (ENNReal.ofReal (2 * r)) ^ (m + 2) * μH[(m : ℝ)] (frontier U ∩ Q) := by
    intro k
    let swapIdx : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin (m + 1) ⊕ Fin (m + 1) :=
      { toFun := fun s => match s with
          | Sum.inl i => if i < k then Sum.inr i else Sum.inl i
          | Sum.inr i => if i < k then Sum.inl i else Sum.inr i
        invFun := fun s => match s with
          | Sum.inl i => if i < k then Sum.inr i else Sum.inl i
          | Sum.inr i => if i < k then Sum.inl i else Sum.inr i
        left_inv := fun s => by cases s with | inl i => by_cases h : i < k <;> simp [h] | inr i => by_cases h : i < k <;> simp [h]
        right_inv := fun s => by cases s with | inl i => by_cases h : i < k <;> simp [h] | inr i => by_cases h : i < k <;> simp [h] }
    let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (m + 1) ⊕ Fin (m + 1) => ℝ)
    let ePerm := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ⊕ Fin (m + 1) => ℝ) swapIdx
    let swap : E m × E m ≃ᵐ E m × E m := (eSum.symm.trans ePerm).trans eSum
    have hmp_swap : MeasurePreserving swap (volume.prod volume) (volume.prod volume) := by
      have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (m + 1) ⊕ Fin (m + 1) => ℝ)
      have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ⊕ Fin (m + 1) => ℝ) swapIdx
      have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (m + 1) ⊕ Fin (m + 1) => ℝ)
      exact h3.comp (h2.comp h1)
    have hperm_apply : ∀ (f : Fin (m + 1) ⊕ Fin (m + 1) → ℝ) (s : Fin (m + 1) ⊕ Fin (m + 1)),
        ePerm f s = f (swapIdx.symm s) := fun f s => by
      simp [ePerm, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    have hswap_fst : ∀ pq : E m × E m, (swap pq).1 = γ k.castSucc pq.1 pq.2 := by
      rintro ⟨p, q⟩
      ext i
      change ePerm (eSum.symm (p, q)) (Sum.inl i) = γ k.castSucc p q i
      rw [hperm_apply]
      by_cases hi : i < k
      · have hsymm : swapIdx.symm (Sum.inl i) = Sum.inr i := by simp [swapIdx, hi]
        rw [hsymm]
        have hi' : (i : ℕ) < (k : ℕ) := hi
        simp only [γ, Fin.val_castSucc, hi', ↓reduceIte]
        rfl
      · have hsymm : swapIdx.symm (Sum.inl i) = Sum.inl i := by simp [swapIdx, hi]
        rw [hsymm]
        have hi' : ¬ ((i : ℕ) < (k : ℕ)) := hi
        simp only [γ, Fin.val_castSucc, hi', ↓reduceIte]
        rfl
    have hswap_snd : ∀ (pq : E m × E m) (i : Fin (m + 1)),
        (swap pq).2 i = if i < k then pq.1 i else pq.2 i := by
      rintro ⟨p, q⟩ i
      change ePerm (eSum.symm (p, q)) (Sum.inr i) = _
      rw [hperm_apply]
      by_cases hi : i < k
      · have hsymm : swapIdx.symm (Sum.inr i) = Sum.inl i := by simp [swapIdx, hi]
        rw [hsymm]; simp only [hi, ↓reduceIte]; rfl
      · have hsymm : swapIdx.symm (Sum.inr i) = Sum.inr i := by simp [swapIdx, hi]
        rw [hsymm]; simp only [hi, ↓reduceIte]; rfl
    have hswap_mem_Q : ∀ pq : E m × E m, pq ∈ Q ×ˢ Q → swap pq ∈ Q ×ˢ Q := by
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      rw [hQeq] at hp hq
      constructor <;> rw [hQeq] <;> intro i _
      · rw [hswap_fst ⟨p, q⟩]
        simp only [γ]; split_ifs
        · exact hq i (Set.mem_univ i)
        · exact hp i (Set.mem_univ i)
      · rw [hswap_snd ⟨p, q⟩ i]
        split_ifs
        · exact hp i (Set.mem_univ i)
        · exact hq i (Set.mem_univ i)
    have hsub1 : {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} ⊆
        swap ⁻¹' ({p' : E m | p' ∈ Q ∧ π k p' ∈ T k} ×ˢ Q) := by
      intro pq ⟨hQ, hT⟩
      have hsq := hswap_mem_Q pq hQ
      refine ⟨⟨hsq.1, ?_⟩, hsq.2⟩
      rwa [hswap_fst pq]
    have hstep1 : (volume.prod volume)
        {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} ≤
        volume {p' : E m | p' ∈ Q ∧ π k p' ∈ T k} * volume Q := by
      calc (volume.prod volume)
            {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k}
          ≤ (volume.prod volume) (swap ⁻¹' ({p' : E m | p' ∈ Q ∧ π k p' ∈ T k} ×ˢ Q)) :=
            measure_mono hsub1
        _ = (volume.prod volume) ({p' : E m | p' ∈ Q ∧ π k p' ∈ T k} ×ˢ Q) :=
            hmp_swap.measure_preimage_emb swap.measurableEmbedding _
        _ = volume {p' : E m | p' ∈ Q ∧ π k p' ∈ T k} * volume Q :=
            Measure.prod_prod _ _
    let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k
    have hmp_fin : MeasurePreserving eFin volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k
    have hsub2 : {p' : E m | p' ∈ Q ∧ π k p' ∈ T k} ⊆
        eFin ⁻¹' (Set.Ioo (x k - r) (x k + r) ×ˢ T k) := by
      intro p' ⟨hpQ, hpT⟩
      rw [hQeq] at hpQ
      exact ⟨hpQ k (Set.mem_univ k), hpT⟩
    have hstep2 : volume {p' : E m | p' ∈ Q ∧ π k p' ∈ T k} ≤
        ENNReal.ofReal (2 * r) * volume (T k) := by
      calc volume {p' : E m | p' ∈ Q ∧ π k p' ∈ T k}
          ≤ volume (eFin ⁻¹' (Set.Ioo (x k - r) (x k + r) ×ˢ T k)) := measure_mono hsub2
        _ = (volume.prod volume) (Set.Ioo (x k - r) (x k + r) ×ˢ T k) :=
            hmp_fin.measure_preimage_emb eFin.measurableEmbedding _
        _ = volume (Set.Ioo (x k - r) (x k + r)) * volume (T k) := Measure.prod_prod _ _
        _ = ENNReal.ofReal (2 * r) * volume (T k) := by
            rw [Real.volume_Ioo]
            congr 2; ring
    have hstep3 : volume (T k) ≤ μH[(m : ℝ)] (frontier U ∩ Q) := by
      have hpi := @hausdorffMeasure_pi_real (Fin m) _
      simp only [Fintype.card_fin] at hpi
      rw [← hpi]
      have hlip : LipschitzWith 1 (π k) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro u v
        simp only [NNReal.coe_one, one_mul]
        rw [dist_pi_le_iff dist_nonneg]
        intro j
        exact dist_le_pi_dist u v (k.succAbove j)
      have h := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg m) (frontier U ∩ Q)
      simpa [T] using h
    calc (volume.prod volume)
          {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k}
        ≤ volume {p' : E m | p' ∈ Q ∧ π k p' ∈ T k} * volume Q := hstep1
      _ ≤ (ENNReal.ofReal (2 * r) * volume (T k)) * (ENNReal.ofReal (2 * r)) ^ (m + 1) := by
          rw [hQvol]; gcongr
      _ ≤ (ENNReal.ofReal (2 * r) * μH[(m : ℝ)] (frontier U ∩ Q)) * (ENNReal.ofReal (2 * r)) ^ (m + 1) := by
          gcongr
      _ = (ENNReal.ofReal (2 * r)) ^ (m + 2) * μH[(m : ℝ)] (frontier U ∩ Q) := by
          ring
  have htotal : (volume.prod volume) (A ×ˢ B) ≤
      ((m + 1 : ℕ) : ENNReal) * ((ENNReal.ofReal (2 * r)) ^ (m + 2) * μH[(m : ℝ)] (frontier U ∩ Q)) := by
    calc (volume.prod volume) (A ×ˢ B)
        ≤ ∑ k : Fin (m + 1), (volume.prod volume)
            {pq : E m × E m | pq ∈ Q ×ˢ Q ∧ π k (γ k.castSucc pq.1 pq.2) ∈ T k} := hprod_le
      _ ≤ ∑ _k : Fin (m + 1),
            ((ENNReal.ofReal (2 * r)) ^ (m + 2) * μH[(m : ℝ)] (frontier U ∩ Q)) :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = ((m + 1 : ℕ) : ENNReal) * ((ENNReal.ofReal (2 * r)) ^ (m + 2) * μH[(m : ℝ)] (frontier U ∩ Q)) := by
          simp
  rw [Measure.prod_prod, hAvol, hBvol, hQvol] at htotal
  have hmul : (ENNReal.ofReal (2 * r)) ^ (m + 2) * (ENNReal.ofReal (2 * r)) ^ m ≤
      (ENNReal.ofReal (2 * r)) ^ (m + 2) * (4 * ((m + 1 : ℕ) : ENNReal) * μH[(m : ℝ)] (frontier U ∩ Q)) := by
    have h4 : (4 : ENNReal) * ((2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹) = 1 := by
      have h22 : (4 : ENNReal) = 2 * 2 := by norm_num
      rw [h22, mul_assoc, ← mul_assoc (2 : ENNReal) (2 : ENNReal)⁻¹,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have hlhs : (ENNReal.ofReal (2 * r)) ^ (m + 2) * (ENNReal.ofReal (2 * r)) ^ m =
        4 * ((2 : ENNReal)⁻¹ * (ENNReal.ofReal (2 * r)) ^ (m + 1) *
          ((2 : ENNReal)⁻¹ * (ENNReal.ofReal (2 * r)) ^ (m + 1))) := by
      have hpow : (ENNReal.ofReal (2 * r)) ^ (m + 2) * (ENNReal.ofReal (2 * r)) ^ m =
          (ENNReal.ofReal (2 * r)) ^ (m + 1) * (ENNReal.ofReal (2 * r)) ^ (m + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      calc (ENNReal.ofReal (2 * r)) ^ (m + 1) * (ENNReal.ofReal (2 * r)) ^ (m + 1)
          = 1 * ((ENNReal.ofReal (2 * r)) ^ (m + 1) * (ENNReal.ofReal (2 * r)) ^ (m + 1)) := by
            rw [one_mul]
        _ = (4 * ((2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹)) *
              ((ENNReal.ofReal (2 * r)) ^ (m + 1) * (ENNReal.ofReal (2 * r)) ^ (m + 1)) := by
            rw [h4]
        _ = 4 * ((2 : ENNReal)⁻¹ * (ENNReal.ofReal (2 * r)) ^ (m + 1) *
              ((2 : ENNReal)⁻¹ * (ENNReal.ofReal (2 * r)) ^ (m + 1))) := by ring
    rw [hlhs]
    calc 4 * ((2 : ENNReal)⁻¹ * (ENNReal.ofReal (2 * r)) ^ (m + 1) *
            ((2 : ENNReal)⁻¹ * (ENNReal.ofReal (2 * r)) ^ (m + 1)))
        ≤ 4 * (((m + 1 : ℕ) : ENNReal) *
            ((ENNReal.ofReal (2 * r)) ^ (m + 2) * μH[(m : ℝ)] (frontier U ∩ Q))) := by gcongr
      _ = (ENNReal.ofReal (2 * r)) ^ (m + 2) *
            (4 * ((m + 1 : ℕ) : ENNReal) * μH[(m : ℝ)] (frontier U ∩ Q)) := by ring
  have hne0 : (ENNReal.ofReal (2 * r)) ^ (m + 2) ≠ 0 := pow_ne_zero _ hQpos.ne'
  have hneTop : (ENNReal.ofReal (2 * r)) ^ (m + 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hinv := mul_le_mul_of_nonneg_left hmul (zero_le (a := ((ENNReal.ofReal (2 * r)) ^ (m + 2))⁻¹))
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul, one_mul] at hinv
  exact hinv

/-- For a bounded open set `U` in `E m`, there is a uniform `R > 0` such that every `x ∈ U` has
    a radius `r ∈ (0, R]` with `volume (U ∩ ball x r) = (1/2) * volume (ball x r)`. -/
private lemma exists_half_ball_radius {m : ℕ} {U : Set (E m)} (hU : IsOpen U) (hUfin : volume U < ⊤) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      volume (U ∩ Metric.ball x r) = (2 : ENNReal)⁻¹ * volume (Metric.ball x r) := by
  let R : ℝ := max 1 ((volume U).toReal + 1)
  have h1R : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one h1R
  refine ⟨R, hRpos, fun x hx => ?_⟩
  rcases Metric.isOpen_iff.mp hU x hx with ⟨δ₀, hδ₀pos, hδ₀sub⟩
  let δ : ℝ := min (δ₀ / 2) (R / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδR : δ ≤ R := (min_le_right _ _).trans (by linarith)
  have hδsub : Metric.ball x δ ⊆ U :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans hδ₀sub
  let g : ℝ → ℝ := fun r => (volume (U ∩ Metric.ball x r)).toReal - (1 / 2) * (2 * r) ^ (m + 1)
  have hgδ : 0 < g δ := by
    have h1 : U ∩ Metric.ball x δ = Metric.ball x δ := Set.inter_eq_right.mpr hδsub
    simp only [g, h1, volume_ball_pi x hδpos]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
    have hpos : 0 < (2 * δ) ^ (m + 1) := pow_pos (by linarith) _
    linarith
  have hgR : g R < 0 := by
    have h1 : (volume (U ∩ Metric.ball x R)).toReal ≤ (volume U).toReal :=
      ENNReal.toReal_mono hUfin.ne (measure_mono Set.inter_subset_left)
    have h2 : (volume U).toReal < R := by
      have : (volume U).toReal + 1 ≤ R := le_max_right _ _
      linarith
    have h3 : 2 * R ≤ (2 * R) ^ (m + 1) := by
      have h2R1 : (1 : ℝ) ≤ 2 * R := by linarith
      calc 2 * R = (2 * R) ^ 1 := (pow_one _).symm
        _ ≤ (2 * R) ^ (m + 1) := pow_le_pow_right₀ h2R1 (Nat.succ_le_succ (Nat.zero_le m))
    simp only [g]
    linarith
  have hgcont : ContinuousOn g (Set.Icc δ R) := by
    have hcont1 : ContinuousOn (fun r => (volume (U ∩ Metric.ball x r)).toReal) (Set.Icc δ R) := by
      rw [Metric.continuousOn_iff]
      intro r hr ε hε
      have hpow_cont : ContinuousAt (fun t : ℝ => (2 * t) ^ (m + 1)) r :=
        Continuous.continuousAt (by fun_prop)
      rcases Metric.continuousAt_iff.mp hpow_cont ε hε with ⟨η, hηpos, hη⟩
      refine ⟨η, hηpos, fun s hs hsr => ?_⟩
      have hrpos : 0 < r := lt_of_lt_of_le hδpos hr.1
      have hspos : 0 < s := lt_of_lt_of_le hδpos hs.1
      have hdiff_le : ∀ a b : ℝ, 0 < a → a ≤ b →
          |(volume (U ∩ Metric.ball x b)).toReal - (volume (U ∩ Metric.ball x a)).toReal| ≤
            |(2 * b) ^ (m + 1) - (2 * a) ^ (m + 1)| := by
        intro a b hapos hab
        have hsub : U ∩ Metric.ball x a ⊆ U ∩ Metric.ball x b :=
          Set.inter_subset_inter_right U (Metric.ball_subset_ball hab)
        have hfinb : volume (U ∩ Metric.ball x b) ≠ ⊤ :=
          ne_top_of_le_ne_top hUfin.ne (measure_mono Set.inter_subset_left)
        have hfina : volume (U ∩ Metric.ball x a) ≠ ⊤ :=
          ne_top_of_le_ne_top hUfin.ne (measure_mono Set.inter_subset_left)
        have hle : (volume (U ∩ Metric.ball x a)).toReal ≤ (volume (U ∩ Metric.ball x b)).toReal :=
          ENNReal.toReal_mono hfinb (measure_mono hsub)
        have hpowle : (2 * a) ^ (m + 1) ≤ (2 * b) ^ (m + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hpowle)]
        have hmeas_a : MeasurableSet (U ∩ Metric.ball x a) :=
          hU.measurableSet.inter isOpen_ball.measurableSet
        have h1 : (volume (U ∩ Metric.ball x b)).toReal - (volume (U ∩ Metric.ball x a)).toReal =
            (volume ((U ∩ Metric.ball x b) \ (U ∩ Metric.ball x a))).toReal := by
          rw [measure_sdiff hsub hmeas_a.nullMeasurableSet hfina, ENNReal.toReal_sub_of_le (measure_mono hsub) hfinb]
        rw [h1]
        have hdiffsub : (U ∩ Metric.ball x b) \ (U ∩ Metric.ball x a) ⊆ Metric.ball x b \ Metric.ball x a := by
          intro z ⟨hzb, hza⟩
          exact ⟨hzb.2, fun h => hza ⟨hzb.1, h⟩⟩
        have hballfinb : volume (Metric.ball x b) ≠ ⊤ := by
          rw [volume_ball_pi x (lt_of_lt_of_le hapos hab)]
          exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        have hballfina : volume (Metric.ball x a) ≠ ⊤ := by
          rw [volume_ball_pi x hapos]
          exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        have h2 : (volume ((U ∩ Metric.ball x b) \ (U ∩ Metric.ball x a))).toReal ≤
            (volume (Metric.ball x b \ Metric.ball x a)).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hballfinb (measure_mono Set.sdiff_subset))
            (measure_mono hdiffsub)
        refine h2.trans_eq ?_
        rw [measure_sdiff (Metric.ball_subset_ball hab) isOpen_ball.measurableSet.nullMeasurableSet hballfina,
          ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hab)) hballfinb,
          volume_ball_pi x (lt_of_lt_of_le hapos hab), volume_ball_pi x hapos,
          ENNReal.toReal_pow, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      rw [Real.dist_eq]
      rcases le_total s r with hsr_le | hrs_le
      · rw [abs_sub_comm]
        calc |(volume (U ∩ Metric.ball x r)).toReal - (volume (U ∩ Metric.ball x s)).toReal|
            ≤ |(2 * r) ^ (m + 1) - (2 * s) ^ (m + 1)| := hdiff_le s r hspos hsr_le
          _ = |(2 * s) ^ (m + 1) - (2 * r) ^ (m + 1)| := abs_sub_comm _ _
          _ < ε := by simpa [Real.dist_eq] using hη hsr
      · calc |(volume (U ∩ Metric.ball x s)).toReal - (volume (U ∩ Metric.ball x r)).toReal|
            ≤ |(2 * s) ^ (m + 1) - (2 * r) ^ (m + 1)| := hdiff_le r s hrpos hrs_le
          _ < ε := by simpa [Real.dist_eq] using hη hsr
    exact hcont1.sub (Continuous.continuousOn (by fun_prop))
  have hzero : (0 : ℝ) ∈ Set.Icc (g R) (g δ) := ⟨hgR.le, hgδ.le⟩
  rcases intermediate_value_Icc' hδR hgcont hzero with ⟨r, hrIcc, hgr⟩
  have hrpos : 0 < r := lt_of_lt_of_le hδpos hrIcc.1
  refine ⟨r, hrpos, hrIcc.2, ?_⟩
  have hfin1 : volume (U ∩ Metric.ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top hUfin.ne (measure_mono Set.inter_subset_left)
  have hfin2 : (2 : ENNReal)⁻¹ * volume (Metric.ball x r) ≠ ⊤ := by
    rw [volume_ball_pi x hrpos]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    volume_ball_pi x hrpos, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
  simp only [g] at hgr
  linarith

/-- Covering `interior K` in `E m` by countably many closed cubes with controlled total surface. -/
private lemma cover_interior_E {m : ℕ} {K : Set (E m)} (hKbd : volume (interior K) < ⊤) :
    ∃ Q : ℕ → Set (E m), (∀ i, IsConvexPolytopeE (Q i)) ∧ interior K ⊆ ⋃ i, Q i ∧
      ∑' i, μH[(m : ℝ)] (frontier (Q i)) ≤
        (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) * μH[(m : ℝ)] (frontier K) := by
  classical
  set U : Set (E m) := interior K
  rcases Set.eq_empty_or_nonempty U with hUempty | hUne
  · refine ⟨fun _ => ∅, fun _ => ⟨∅, by simp⟩, by simp [hUempty], ?_⟩
    simp
  rcases exists_half_ball_radius isOpen_interior hKbd with ⟨R, hRpos, hrad⟩
  choose r hr_pos hr_le hr_vol using hrad
  let r' : E m → ℝ := fun x => if hx : x ∈ U then r x hx else 0
  have hr'_le : ∀ x ∈ U, r' x ≤ R := fun x hx => by
    simp only [r', hx, ↓reduceDIte]
    exact hr_le x hx
  rcases Vitali.exists_disjoint_subfamily_covering_enlargement_ball U id r' R hr'_le 4 (by norm_num)
    with ⟨u, huU, hu_disj, hu_cov⟩
  have hu_count : u.Countable := by
    refine hu_disj.countable_of_isOpen (fun a _ => isOpen_ball) (fun a ha => ?_)
    have hpos : 0 < r' a := by
      simp only [r', huU ha, ↓reduceDIte]
      exact hr_pos a (huU ha)
    exact ⟨a, Metric.mem_ball_self hpos⟩
  have : Countable u := hu_count.to_subtype
  rcases exists_injective_nat u with ⟨enc, henc⟩
  let Q : ℕ → Set (E m) := fun n =>
    if h : ∃ b : u, enc b = n then
      Metric.closedBall (h.choose : E m) (4 * r' (h.choose : E m))
    else ∅
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro n
    dsimp only [Q]
    split_ifs with h
    · have hpos : 0 ≤ 4 * r' (h.choose : E m) := by
        have := hr_pos (h.choose : E m) (huU h.choose.2)
        simp only [r', huU h.choose.2, ↓reduceDIte]
        linarith
      exact isConvexPolytopeE_closedBall _ hpos
    · exact ⟨∅, by simp⟩
  · intro x hx
    rcases hu_cov x hx with ⟨b, hb, hsub⟩
    refine Set.mem_iUnion.mpr ⟨enc ⟨b, hb⟩, ?_⟩
    have hex : ∃ b' : u, enc b' = enc ⟨b, hb⟩ := ⟨⟨b, hb⟩, rfl⟩
    dsimp only [Q]
    rw [dif_pos hex]
    have heq : hex.choose = ⟨b, hb⟩ := henc hex.choose_spec
    rw [heq]
    have hxball : x ∈ Metric.ball x (r' x) := by
      simp only [Metric.mem_ball, dist_self, r', hx, ↓reduceDIte]
      exact hr_pos x hx
    exact Metric.ball_subset_closedBall (hsub hxball)
  · have htsum_eq : ∑' n : ℕ, μH[(m : ℝ)] (frontier (Q n)) =
        ∑' b : u, μH[(m : ℝ)] (frontier (Metric.closedBall (b : E m) (4 * r' (b : E m)))) := by
      rw [← henc.tsum_eq (f := fun n => μH[(m : ℝ)] (frontier (Q n)))]
      · apply tsum_congr
        intro b
        have hex : ∃ b' : u, enc b' = enc b := ⟨b, rfl⟩
        dsimp only [Q]
        rw [dif_pos hex, henc hex.choose_spec]
      · intro n hn
        by_contra hnot
        have hQn : Q n = ∅ := dif_neg hnot
        exact hn (by simp [hQn])
    rw [htsum_eq]
    have hbound : ∀ b : u,
        μH[(m : ℝ)] (frontier (Metric.closedBall (b : E m) (4 * r' (b : E m)))) ≤
          (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) *
            μH[(m : ℝ)] (frontier U ∩ Metric.ball (b : E m) (r' (b : E m))) := by
      intro b
      have hbU : (b : E m) ∈ U := huU b.2
      have hrb_pos : 0 < r' (b : E m) := by
        simp only [r', hbU, ↓reduceDIte]
        exact hr_pos (b : E m) hbU
      have hrb_vol : volume (U ∩ Metric.ball (b : E m) (r' (b : E m))) =
          (2 : ENNReal)⁻¹ * volume (Metric.ball (b : E m) (r' (b : E m))) := by
        simpa [r', hbU] using hr_vol (b : E m) hbU
      have h1 := hausdorffMeasure_frontier_closedBall_le (b : E m) (r := 4 * r' (b : E m)) (by linarith)
      have h2 := rel_isoperimetric_cube isOpen_interior (b : E m) hrb_pos hrb_vol
      have hpow : (ENNReal.ofReal (4 * r' (b : E m))) ^ m =
          (2 : ENNReal) ^ m * (ENNReal.ofReal (2 * r' (b : E m))) ^ m := by
        have h4eq : 4 * r' (b : E m) = 2 * (2 * r' (b : E m)) := by ring
        rw [h4eq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
        have h2e : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
        rw [h2e]
      calc μH[(m : ℝ)] (frontier (Metric.closedBall (b : E m) (4 * r' (b : E m))))
          ≤ (2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) * (ENNReal.ofReal (4 * r' (b : E m))) ^ m := h1
        _ = (2 * ((m + 1 : ℕ) : ENNReal) * (4 : ENNReal) ^ m) * (ENNReal.ofReal (2 * r' (b : E m))) ^ m := by
            rw [hpow]
            have h4p : (4 : ENNReal) ^ m = (2 : ENNReal) ^ m * (2 : ENNReal) ^ m := by
              rw [← mul_pow]; norm_num
            rw [h4p]
            ring
        _ ≤ (2 * ((m + 1 : ℕ) : ENNReal) * (4 : ENNReal) ^ m) *
              (4 * ((m + 1 : ℕ) : ENNReal) * μH[(m : ℝ)] (frontier U ∩ Metric.ball (b : E m) (r' (b : E m)))) := by
            gcongr
        _ = (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) *
              μH[(m : ℝ)] (frontier U ∩ Metric.ball (b : E m) (r' (b : E m))) := by ring
    calc ∑' b : u, μH[(m : ℝ)] (frontier (Metric.closedBall (b : E m) (4 * r' (b : E m))))
        ≤ ∑' b : u, ((8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) *
            μH[(m : ℝ)] (frontier U ∩ Metric.ball (b : E m) (r' (b : E m)))) :=
          ENNReal.tsum_le_tsum hbound
      _ = (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) *
            ∑' b : u, μH[(m : ℝ)] (frontier U ∩ Metric.ball (b : E m) (r' (b : E m))) :=
          ENNReal.tsum_mul_left
      _ = (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) *
            μH[(m : ℝ)] (⋃ b : u, (frontier U ∩ Metric.ball (b : E m) (r' (b : E m)))) := by
          congr 1
          refine (measure_iUnion ?_ (fun b => isClosed_frontier.measurableSet.inter isOpen_ball.measurableSet)).symm
          intro b₁ b₂ hne
          have hd : Disjoint (Metric.ball (b₁ : E m) (r' (b₁ : E m))) (Metric.ball (b₂ : E m) (r' (b₂ : E m))) :=
            hu_disj b₁.2 b₂.2 (fun h => hne (Subtype.ext h))
          exact hd.mono Set.inter_subset_right Set.inter_subset_right
      _ ≤ (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) * μH[(m : ℝ)] (frontier K) := by
          gcongr
          refine Set.iUnion_subset fun b => Set.inter_subset_left.trans ?_
          intro z ⟨hz1, hz2⟩
          exact ⟨closure_mono interior_subset hz1, by rwa [interior_interior] at hz2⟩

/-- Covering `frontier K` in `E m` when `0 < μH[m] (frontier K) < ⊤`. -/
private lemma cover_frontier_E {m : ℕ} {K : Set (E m)}
    (hpos : 0 < μH[(m : ℝ)] (frontier K)) (hfin : μH[(m : ℝ)] (frontier K) < ⊤) :
    ∃ R : ℕ → Set (E m), (∀ i, IsConvexPolytopeE (R i)) ∧ frontier K ⊆ ⋃ i, R i ∧
      ∑' i, μH[(m : ℝ)] (frontier (R i)) ≤
        (4 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) * μH[(m : ℝ)] (frontier K) := by
  classical
  have hlt : μH[(m : ℝ)] (frontier K) < 2 * μH[(m : ℝ)] (frontier K) := by
    rw [mul_comm (2 : ENNReal)]
    conv_lhs => rw [← mul_one (μH[(m : ℝ)] (frontier K))]
    exact ENNReal.mul_lt_mul_right hpos.ne' hfin.ne (by norm_num)
  have hle_sup :
      (⨅ (t : ℕ → Set (E m)) (_ : frontier K ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ 1),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (m : ℝ)) ≤ μH[(m : ℝ)] (frontier K) := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le (1 : ENNReal) zero_lt_one le_rfl
  have hinf_lt :
      (⨅ (t : ℕ → Set (E m)) (_ : frontier K ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ 1),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (m : ℝ)) < 2 * μH[(m : ℝ)] (frontier K) :=
    lt_of_le_of_lt hle_sup hlt
  rcases iInf_lt_iff.mp hinf_lt with ⟨t, ht⟩
  rcases iInf_lt_iff.mp ht with ⟨htcov, ht⟩
  rcases iInf_lt_iff.mp ht with ⟨htdiam, htsum⟩
  let R : ℕ → Set (E m) := fun n =>
    if h : (t n).Nonempty then Metric.closedBall h.some (Metric.ediam (t n)).toReal else ∅
  refine ⟨R, ?_, ?_, ?_⟩
  · intro n
    dsimp only [R]
    split_ifs with h
    · exact isConvexPolytopeE_closedBall _ ENNReal.toReal_nonneg
    · exact ⟨∅, by simp⟩
  · intro x hx
    rcases Set.mem_iUnion.mp (htcov hx) with ⟨n, hxn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hne : (t n).Nonempty := ⟨x, hxn⟩
    dsimp only [R]
    rw [dif_pos hne, Metric.mem_closedBall]
    have hed : edist x hne.some ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hxn hne.some_mem
    have hneTop : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (htdiam n)
    rw [dist_edist]
    exact ENNReal.toReal_mono hneTop hed
  · have hterm : ∀ n : ℕ,
        μH[(m : ℝ)] (frontier (R n)) ≤
          (2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) *
            (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (m : ℝ)) := by
      intro n
      dsimp only [R]
      split_ifs with hne
      · have hneTop : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (htdiam n)
        have h1 := hausdorffMeasure_frontier_closedBall_le hne.some
          (r := (Metric.ediam (t n)).toReal) ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_toReal hneTop] at h1
        have hsup : (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (m : ℝ)) = Metric.ediam (t n) ^ m := by
          simp [hne, ENNReal.rpow_natCast]
        rw [hsup]
        exact h1
      · simp
    calc ∑' n, μH[(m : ℝ)] (frontier (R n))
        ≤ ∑' n, ((2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) *
            (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (m : ℝ))) := ENNReal.tsum_le_tsum hterm
      _ = (2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) *
            ∑' n, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (m : ℝ)) := ENNReal.tsum_mul_left
      _ ≤ (2 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) * (2 * μH[(m : ℝ)] (frontier K)) := by
          gcongr
      _ = (4 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) * μH[(m : ℝ)] (frontier K) := by ring

/-- Every polytope in `E m` is compact. -/
private lemma isCompact_of_isPolytopeE {m : ℕ} {K : Set (E m)} (hK : IsPolytopeE K) :
    IsCompact K := by
  rcases hK with ⟨F, rfl⟩
  exact F.finite_toSet.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

/-- Main covering theorem in `E m = Fin (m + 1) → ℝ`. -/
private lemma main_in_E (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (E m), IsPolytopeE K →
      ∃ P : ℕ → Set (E m), (∀ i, IsConvexPolytopeE (P i)) ∧ K ⊆ ⋃ i, P i ∧
        ∑' i, μH[(m : ℝ)] (frontier (P i)) ≤ ENNReal.ofReal C * μH[(m : ℝ)] (frontier K) := by
  classical
  let C : ℝ := 8 * ((m + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ m + 4 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun K hK => ?_⟩
  have hKcomp : IsCompact K := isCompact_of_isPolytopeE hK
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hKvol : volume (interior K) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) hKcomp.measure_lt_top
  -- Case 1: μH[m] (frontier K) = 0
  by_cases hzero : μH[(m : ℝ)] (frontier K) = 0
  · have hint_empty : interior K = ∅ := by
      by_contra hne
      rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
      rcases exists_half_ball_radius isOpen_interior hKvol with ⟨_, _, hrad⟩
      rcases hrad x hx with ⟨r, hrpos, _, hrvol⟩
      have hiso := rel_isoperimetric_cube isOpen_interior x hrpos hrvol
      have hsub : frontier (interior K) ∩ Metric.ball x r ⊆ frontier K :=
        Set.inter_subset_left.trans fun z ⟨hz1, hz2⟩ =>
          ⟨closure_mono interior_subset hz1, by rwa [interior_interior] at hz2⟩
      have h0 : μH[(m : ℝ)] (frontier (interior K) ∩ Metric.ball x r) = 0 :=
        le_antisymm ((measure_mono hsub).trans (le_of_eq hzero)) bot_le
      rw [h0, mul_zero] at hiso
      have hpos : 0 < (ENNReal.ofReal (2 * r)) ^ m :=
        ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) m
      exact absurd hiso (not_le_of_gt hpos)
    have hKeq : K = frontier K := by
      rw [frontier, hKclosed.closure_eq, hint_empty, Set.sdiff_empty]
    rcases hK with ⟨F, hKF⟩
    let eqF := F.equivFin
    let P : ℕ → Set (E m) := fun i =>
      if h : i < F.card then convexHull ℝ (((eqF.symm ⟨i, h⟩ : F) : Finset (E m)) : Set (E m)) else ∅
    refine ⟨P, ?_, ?_, ?_⟩
    · intro i
      dsimp only [P]
      split_ifs with h
      · exact ⟨(eqF.symm ⟨i, h⟩ : F), rfl⟩
      · exact ⟨∅, by simp⟩
    · intro x hx
      rw [hKF] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨s, hsF, hxs⟩
      let idx := eqF ⟨s, hsF⟩
      refine Set.mem_iUnion.mpr ⟨idx.1, ?_⟩
      dsimp only [P]
      rw [dif_pos idx.2]
      have hback : eqF.symm ⟨idx.1, idx.2⟩ = ⟨s, hsF⟩ := by
        simp [idx]
      rw [hback]
      exact hxs
    · have hzero_i : ∀ i, μH[(m : ℝ)] (frontier (P i)) = 0 := by
        intro i
        dsimp only [P]
        split_ifs with h
        · let sF : F := eqF.symm ⟨i, h⟩
          have hsubK : convexHull ℝ ((sF : Finset (E m)) : Set (E m)) ⊆ K := by
            rw [hKF]
            exact Set.subset_biUnion_of_mem (u := fun s : Finset (E m) => convexHull ℝ (s : Set (E m))) sF.2
          have hcl : IsClosed (convexHull ℝ ((sF : Finset (E m)) : Set (E m))) :=
            ((sF : Finset (E m)).finite_toSet.isCompact_convexHull ℝ).isClosed
          have hfr : frontier (convexHull ℝ ((sF : Finset (E m)) : Set (E m))) ⊆ frontier K := by
            rw [← hKeq]
            exact (frontier_subset_iff_isClosed.mpr hcl).trans hsubK
          exact le_antisymm ((measure_mono hfr).trans (le_of_eq hzero)) bot_le
        · simp
      simp [hzero_i]
  -- Case 2: μH[m] (frontier K) = ⊤
  by_cases htop : μH[(m : ℝ)] (frontier K) = ⊤
  · rcases hKcomp.isBounded.subset_closedBall (0 : E m) with ⟨R, hKR⟩
    let R' := max R 0
    refine ⟨fun i => if i = 0 then Metric.closedBall (0 : E m) R' else ∅, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs
      · exact isConvexPolytopeE_closedBall 0 (le_max_right _ _)
      · exact ⟨∅, by simp⟩
    · intro x hx
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [↓reduceIte]
      exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hKR hx)
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']
      exact le_top
  -- Case 3: 0 < μH[m] (frontier K) < ⊤
  have hpos : 0 < μH[(m : ℝ)] (frontier K) := pos_iff_ne_zero.mpr hzero
  have hfin : μH[(m : ℝ)] (frontier K) < ⊤ := lt_top_iff_ne_top.mpr htop
  rcases cover_interior_E hKvol with ⟨Q, hQpoly, hQcov, hQsum⟩
  rcases cover_frontier_E hpos hfin with ⟨R, hRpoly, hRcov, hRsum⟩
  let P : ℕ → Set (E m) := fun n => if n % 2 = 0 then Q (n / 2) else R (n / 2)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n
    dsimp only [P]
    split_ifs
    · exact hQpoly _
    · exact hRpoly _
  · intro x hx
    by_cases hxint : x ∈ interior K
    · rcases Set.mem_iUnion.mp (hQcov hxint) with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨2 * i, ?_⟩
      have hdiv : (2 * i) / 2 = i := by omega
      simp [P, hdiv, hi]
    · have hxfr : x ∈ frontier K := ⟨subset_closure hx, hxint⟩
      rcases Set.mem_iUnion.mp (hRcov hxfr) with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨2 * i + 1, ?_⟩
      have hdiv : (2 * i + 1) / 2 = i := by omega
      simp [P, hdiv, hi]
  · have hsplit : ∑' n, μH[(m : ℝ)] (frontier (P n)) =
        (∑' i, μH[(m : ℝ)] (frontier (Q i))) + (∑' i, μH[(m : ℝ)] (frontier (R i))) := by
      rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
      congr 1
      · apply tsum_congr; intro i
        have hdiv : (2 * i) / 2 = i := by omega
        simp [P, hdiv]
      · apply tsum_congr; intro i
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simp [P, hdiv]
    rw [hsplit]
    have hCeq : ENNReal.ofReal C =
        (8 * ((m + 1 : ℕ) : ENNReal) ^ 2 * (4 : ENNReal) ^ m) +
        (4 * ((m + 1 : ℕ) : ENNReal) * (2 : ENNReal) ^ m) := by
      simp only [C]
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast]
        norm_num
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        norm_num
    rw [hCeq, add_mul]
    exact add_le_add hQsum hRsum

/-- Equivalence `EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ)` is 1-Lipschitz forward and
    `√d`-Lipschitz backward. -/
private lemma lipschitz_toFun (d : ℕ) :
    LipschitzWith 1 (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (x - y) i

private lemma lipschitz_symm (d : ℕ) :
    LipschitzWith (Real.sqrt d).toNNReal
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg d), dist_eq_norm, dist_eq_norm, ← map_sub]
  set z := x - y
  have hsq : ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm z‖ ^ 2 ≤
      (Real.sqrt d * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖z i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = (d : ℝ) * ‖z‖ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg z))

end OMA.S_mo_210722_Proof

theorem OMA.solution : type_of% @OMA.S_mo_210722.main := by
  intro d
  cases d with
  | zero =>
    refine ⟨1, zero_lt_one, fun K _ _ => ?_⟩
    refine ⟨fun _ => K, ?_, fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩, ?_⟩
    · intro _
      rcases Set.eq_empty_or_nonempty K with rfl | ⟨x, hx⟩
      · exact ⟨∅, by simp⟩
      · refine ⟨{x}, ?_⟩
        ext y
        simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
        rw [Subsingleton.elim y x]
        exact ⟨fun _ => rfl, fun _ => hx⟩
    · simp [OMA.S_mo_210722.surface]
  | succ m =>
    rcases OMA.S_mo_210722_Proof.main_in_E m with ⟨C_E, hC_E_pos, hmain⟩
    let L : ℝ := (Real.sqrt (m + 1 : ℕ)) ^ m
    have hLpos : 0 < L := pow_pos (Real.sqrt_pos.mpr (by positivity)) m
    refine ⟨L * C_E, mul_pos hLpos hC_E_pos, fun K hK _ => ?_⟩
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)
    have hKe : OMA.S_mo_210722_Proof.IsPolytopeE (e '' K) := by
      rcases hK with ⟨F, rfl⟩
      classical
      refine ⟨F.image (fun s => s.image e), ?_⟩
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_image, exists_prop]
      constructor
      · rintro ⟨x, ⟨s, hsF, hxs⟩, rfl⟩
        refine ⟨s.image e, ⟨s, hsF, rfl⟩, ?_⟩
        rw [Finset.coe_image]
        change e x ∈ convexHull ℝ (e.toLinearMap '' (s : Set (EuclideanSpace ℝ (Fin (m + 1)))))
        rw [← LinearMap.image_convexHull e.toLinearMap]
        exact ⟨x, hxs, rfl⟩
      · rintro ⟨_, ⟨s, hsF, rfl⟩, hy⟩
        rw [Finset.coe_image] at hy
        change y ∈ convexHull ℝ (e.toLinearMap '' (s : Set (EuclideanSpace ℝ (Fin (m + 1))))) at hy
        rw [← LinearMap.image_convexHull e.toLinearMap] at hy
        rcases hy with ⟨x, hxs, rfl⟩
        exact ⟨x, ⟨s, hsF, hxs⟩, rfl⟩
    rcases hmain (e '' K) hKe with ⟨P, hPpoly, hPcov, hPsum⟩
    refine ⟨fun i => e.symm '' P i, ?_, ?_, ?_⟩
    · intro i
      rcases hPpoly i with ⟨s, hsi⟩
      classical
      refine ⟨s.image e.symm, ?_⟩
      dsimp only
      rw [hsi, Finset.coe_image]
      change e.symm.toLinearMap '' convexHull ℝ (s : Set (OMA.S_mo_210722_Proof.E m)) =
        convexHull ℝ (e.symm.toLinearMap '' (s : Set (OMA.S_mo_210722_Proof.E m)))
      exact LinearMap.image_convexHull e.symm.toLinearMap _
    · intro x hx
      rcases Set.mem_iUnion.mp (hPcov ⟨x, hx, rfl⟩) with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨i, ⟨e x, hi, e.symm_apply_apply x⟩⟩
    · have hcast : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
      have hterm : ∀ i, OMA.S_mo_210722.surface (e.symm '' P i) ≤
          ENNReal.ofReal L * MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (frontier (P i)) := by
        intro i
        simp only [OMA.S_mo_210722.surface, hcast]
        have hfr : frontier (e.symm '' P i) = e.symm '' frontier (P i) :=
          (e.symm.toHomeomorph.image_frontier (P i)).symm
        rw [hfr]
        have hlip := (OMA.S_mo_210722_Proof.lipschitz_symm (m + 1)).hausdorffMeasure_image_le
          (Nat.cast_nonneg m) (frontier (P i))
        refine hlip.trans_eq ?_
        congr 1
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
        simp [ENNReal.ofReal]
      have hfrontK : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (frontier (e '' K)) ≤
          OMA.S_mo_210722.surface K := by
        simp only [OMA.S_mo_210722.surface, hcast]
        have hfr : frontier (e '' K) = e '' frontier K :=
          (e.toHomeomorph.image_frontier K).symm
        rw [hfr]
        have hlip := (OMA.S_mo_210722_Proof.lipschitz_toFun (m + 1)).hausdorffMeasure_image_le
          (Nat.cast_nonneg m) (frontier K)
        simpa using hlip
      calc ∑' i, OMA.S_mo_210722.surface (e.symm '' P i)
          ≤ ∑' i, (ENNReal.ofReal L * MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (frontier (P i))) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal L * ∑' i, MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (frontier (P i)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal L * (ENNReal.ofReal C_E * MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (frontier (e '' K))) := by
            gcongr
        _ ≤ ENNReal.ofReal L * (ENNReal.ofReal C_E * OMA.S_mo_210722.surface K) := by
            gcongr
        _ = ENNReal.ofReal (L * C_E) * OMA.S_mo_210722.surface K := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hLpos.le]
