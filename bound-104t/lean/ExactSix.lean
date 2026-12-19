import SharpKernel
import ExactPartitionCertificates
import MiddlePartitionCertificates

/-! Apply the real determinant envelopes to the integer cross roots of a sextuple. -/
namespace PairwiseSquares.ExactSix
open SharpKernel MinorParity

private theorem cross_eq {v : Fin 6 → Int} (g : RootGrid v) (i j : Fin 3) :
    Real.sqrt ((v (row i):ℝ)+(v (col j):ℝ))=(g.r i j:ℝ) := by
  have sq : (g.r i j:ℝ)^2=(v (row i):ℝ)+(v (col j):ℝ) := by
    rw [sq]; exact_mod_cast g.square i j
  rw [←sq,Real.sqrt_sq (by exact_mod_cast g.nonneg i j)]

private theorem mixed_eq {v : Fin 6 → Int} (g : RootGrid v) (i k j l : Fin 3) :
    diff (v (row i):ℝ) (v (row k):ℝ) (v (col j):ℝ) (v (col l):ℝ) = (g.mixed i k j l :ℝ) := by
  simp only [diff,cross_eq g,RootGrid.mixed,Int.cast_sub]

private theorem gaps (v : Fin 6 → Int)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j)) :
    (v (row 0):ℝ)≤v (row 1) ∧ (v (row 1):ℝ)≤v (row 2) ∧
    (v (col 0):ℝ)≤v (col 1) ∧ (v (col 1):ℝ)≤v (col 2) := by
  exact_mod_cast And.intro (ord 0 1 (by decide)).1.le (And.intro (ord 1 2 (by decide)).1.le
    (And.intro (ord 0 1 (by decide)).2.le (ord 1 2 (by decide)).2.le))

theorem grid_envelope_product (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    {L : Int} (hl : 0<L) (low : 0<v 0+v 3) (root : L^4≤(v 0+v 3)*(v 1+v 4)) :
    128*L^10*g.det ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  obtain ⟨a,b,c,d⟩ := gaps v ord
  have rs : (L:ℝ)^4≤((v (row 0):ℝ)+(v (col 0):ℝ))*((v (row 1):ℝ)+(v (col 1):ℝ)) := by exact_mod_cast root
  have hp : (0:ℝ)<(v (row 0):ℝ)+(v (col 0):ℝ) := by exact_mod_cast low
  have h := determinant_bound_product (by exact_mod_cast hl) hp rs a b c d
  simp only [mixed_eq g] at h
  unfold RootGrid.det
  exact_mod_cast h

theorem gap_product (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    (dvd : 8 ∣ g.det) {L : Int} (hl : 0<L) (low : 0<v 0+v 3)
    (root : L^4≤(v 0+v 3)*(v 1+v 4)) :
    1024*L^10 ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  have pos := SixMinor.grid_det_positive v g ord (L:=1) (by decide) (by omega)
  obtain ⟨k,hk⟩ := dvd
  have eight : 8≤g.det := by omega
  calc
    1024*L^10 = 128*L^10*8 := by ring
    _ ≤ 128*L^10*g.det := by gcongr
    _ ≤ _ := grid_envelope_product v g ord hl low root

theorem grid_envelope (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    {L : Int} (hl : 0<L) (root : L*L≤v 0+v 3) :
    128*L^10*g.det ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  obtain ⟨a,b,c,d⟩ := gaps v ord
  have rs : (L:ℝ)^2≤(v (row 0):ℝ)+(v (col 0):ℝ) := by rw [sq]; exact_mod_cast root
  have h := determinant_bound (by exact_mod_cast hl) rs a b c d
  simp only [mixed_eq g] at h
  unfold RootGrid.det
  exact_mod_cast h

theorem grid_lower (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    {M : Int} (hm : 0<M) (low : 0<v 0+v 3) (top : v 2+v 5≤M*M) :
    3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) ≤ 128*M^10*g.det := by
  obtain ⟨a,b,c,d⟩ := gaps v ord
  have rs : (v (row 2):ℝ)+(v (col 2):ℝ)≤(M:ℝ)^2 := by rw [sq]; exact_mod_cast top
  have hp : (0:ℝ)<(v (row 0):ℝ)+(v (col 0):ℝ) := by exact_mod_cast low
  have h := determinant_lower (by exact_mod_cast hm) hp rs a b c d
  simp only [mixed_eq g] at h
  unfold RootGrid.det
  exact_mod_cast h

theorem condition_of_grid (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    (dvd : 8 ∣ g.det) : MinorBounds.MinorCondition v 1024 := by
  intro L hl root
  right
  have positive := SixMinor.grid_det_positive v g ord hl root
  obtain ⟨k,hk⟩ := dvd
  have low : 8≤g.det := by omega
  calc
    1024*L^10 = 128*L^10*8 := by ring
    _ ≤ 128*L^10*g.det := by gcongr
    _ ≤ _ := grid_envelope v g ord hl root

private theorem product_bridge : AllPartitions.GridBridge (fun u => MiddlePartitions.ProductCondition u 1024) := by
  intro v g ord dvd L hl low root
  simpa only [MiddlePartitions.factors,PartitionAMGM.Six.prod,mul_assoc]
    using gap_product v g ord dvd hl low root

theorem largest_gt_of_single_root (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000≤v 0+v 1+v 2+v 3) : 5_353_600_000_000<v 5 :=
  ExactPartitionCertificates.largest_of_conditions v h frontier
    (fun _ => AllPartitions.conditions_of_bridge v h condition_of_grid)

theorem ten_trillion_single_root_cap (v : Fin 6 → Int) (h : PositiveSix v)
    (cap : v 5≤10_000_000_000_000) : v 0+v 1+v 2+v 3<37_611_300_000_000 :=
  ExactPartitionCertificates.cutoff_of_conditions v h cap
    (fun _ => AllPartitions.conditions_of_bridge v h condition_of_grid)

theorem largest_gt_of_frontier (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000≤v 0+v 1+v 2+v 3) : 5_361_000_000_000<v 5 :=
  MiddlePartitionCertificates.largest_of_bridge v h frontier product_bridge

theorem ten_trillion_sum_cap (v : Fin 6 → Int) (h : PositiveSix v)
    (cap : v 5≤10_000_000_000_000) : v 0+v 1+v 2+v 3<37_559_000_000_000 :=
  MiddlePartitionCertificates.cutoff_of_bridge v h cap product_bridge

private theorem necessity (v : Fin 6 → Int) (h : PositiveSix v) {L : Int}
    (hl : 0<L) (low : L*L≤v 0+v 3) :
    1024*L^10 ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  let g := RootGrid.ofPositive v h
  have ord (i j : Fin 3) (ij : i<j) : v (row i)<v (row j) ∧ v (col i)<v (col j) :=
    ⟨h.2.1 _ _ (by change i.val<j.val; omega),h.2.1 _ _ (by change i.val+3<j.val+3; omega)⟩
  have pos := SixMinor.grid_det_positive v g ord hl low
  obtain ⟨k,dvd⟩ := g.det_dvd_eight h
  have eight : 8≤g.det := by omega
  calc
    1024*L^10 = 128*L^10*8 := by ring
    _ ≤ 128*L^10*g.det := by gcongr
    _ ≤ _ := grid_envelope v g ord hl low

/-- Reject a concrete base four under a cap before generating either extension. -/
theorem four_cap_test (v : Fin 6 → Int) (h : PositiveSix v) {L B : Int}
    (hl : 0<L) (low : L*L≤v 0+v 3) (cap : v 5≤B) :
    4096*L^10 ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(B-v 3)^3 := by
  let p := 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)
  let c := v 4-v 3
  let d := v 5-v 4
  have cv : 0≤c := by dsimp [c]; have := h.2.1 3 4 (by decide); omega
  have dv : 0≤d := by dsimp [d]; have := h.2.1 4 5 (by decide); omega
  have pv : 0≤p := by
    have a := h.2.1 0 1 (by decide); have b := h.2.1 1 2 (by decide)
    dsimp [p]; exact mul_nonneg (mul_nonneg (mul_nonneg (by decide) (by omega)) (by omega)) (by omega)
  have s : v 5-v 3=c+d := by dsimp [c,d]; omega
  have raw := necessity v h hl low
  change 1024*L^10 ≤ p*c*d*(v 5-v 3) at raw
  rw [s] at raw
  have amgm : 4*c*d≤(c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have room : c+d≤B-v 3 := by omega
  calc
    4096*L^10 ≤ 4*(p*c*d*(c+d)) := by omega
    _ = p*((4*c*d)*(c+d)) := by ring
    _ ≤ p*((c+d)^2*(c+d)) := by gcongr
    _ = p*(c+d)^3 := by ring
    _ ≤ p*(B-v 3)^3 := by gcongr

/-- A known lower frontier for the four-smallest sum also prunes all completions of a triple. -/
theorem three_cap_test (v : Fin 6 → Int) (h : PositiveSix v) {L B S : Int}
    (hl : 0<L) (low : L*L≤S-v 1-v 2) (frontier : S≤v 0+v 1+v 2+v 3) (cap : v 5≤B) :
    4096*L^10 ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(B+v 0+v 1+v 2-S)^3 := by
  have a := h.2.1 0 1 (by decide); have b := h.2.1 1 2 (by decide)
  have d := h.2.1 3 5 (by decide)
  apply le_trans (four_cap_test v h hl (by omega) cap)
  have room : B-v 3 ≤ B+v 0+v 1+v 2-S := by omega
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) room 3)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by decide) (by omega)) (by omega)) (by omega)

#print axioms largest_gt_of_frontier
#print axioms ten_trillion_sum_cap
#print axioms three_cap_test

end PairwiseSquares.ExactSix
