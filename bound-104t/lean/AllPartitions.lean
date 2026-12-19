import SixMinor
import PartitionAMGM

/-! The three active splits of six ordered members yield simultaneous linear
    bounds on their five gaps. Every constant is checked with exact integers. -/
namespace PairwiseSquares.AllPartitions
open PartitionAMGM MinorParity

def internallyOrdered (p : Fin 6 → Fin 6) : Prop :=
  ∀ i j : Fin 3, i<j → p (row i)<p (row j) ∧ p (col i)<p (col j)

/-- A grid theorem need only assume that both triples increase and that eight divides
    the integer determinant. -/
def GridBridge (condition : (Fin 6 → Int) → Prop) : Prop :=
  ∀ (v : Fin 6 → Int) (g : RootGrid v),
    (∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j)) →
    8 ∣ g.det → condition v

def Bridge (C : Int) : Prop := GridBridge (fun v => MinorBounds.MinorCondition v C)

/-- Every split into two internally increasing triples satisfies the grid theorem. -/
theorem permuted_grid (v : Fin 6 → Int) (h : PositiveSix v) {condition : (Fin 6 → Int) → Prop}
    (bridge : GridBridge condition) (p : Fin 6 → Fin 6)
    (inj : ∀ i j, i≠j → p i≠p j) (ord : internallyOrdered p) :
    condition (v ∘ p) := by
  have pair (i j : Fin 6) (ne : i≠j) : IsSquare (v (p i)+v (p j)) := by
    by_cases ij : p i<p j
    · exact h.2.2 _ _ ij
    · have diff := inj i j ne
      simpa only [Int.add_comm] using h.2.2 (p j) (p i) (by omega)
  let g := RootGrid.ofCross (v ∘ p) (fun i j => pair (row i) (col j) (by
    intro eq; have x := congrArg Fin.val eq; change i.val=j.val+3 at x; omega))
  apply bridge (v ∘ p) g
  · intro i j ij
    exact ⟨h.2.1 _ _ (ord i j ij).1,h.2.1 _ _ (ord i j ij).2⟩
  · exact g.det_dvd_eight_of_parity (fun i j ne => ParityGaps.pairParity v h (inj i j ne))

theorem permuted_of_bridge (v : Fin 6 → Int) (h : PositiveSix v) {C : Int}
    (bridge : Bridge C) (p : Fin 6 → Fin 6)
    (inj : ∀ i j, i≠j → p i≠p j) (ord : internallyOrdered p) :
    MinorBounds.MinorCondition (v ∘ p) C := permuted_grid v h bridge p inj ord

theorem permuted_minor (v : Fin 6 → Int) (h : PositiveSix v) (p : Fin 6 → Fin 6)
    (inj : ∀ i j, i≠j → p i≠p j) (ord : internallyOrdered p) :
    MinorBounds.MinorCondition (v ∘ p) 256 :=
  permuted_of_bridge v h SixMinor.condition_of_grid p inj ord

def split015 (i : Fin 6) : Fin 6 :=
  match i.val with | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 2 | 4 => 3 | _ => 4
def split045 (i : Fin 6) : Fin 6 :=
  match i.val with | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 1 | 4 => 2 | _ => 3

structure Conditions (v : Fin 6 → Int) (C : Int) : Prop where
  first : MinorBounds.MinorCondition v C
  second : MinorBounds.MinorCondition (v ∘ split015) C
  third : MinorBounds.MinorCondition (v ∘ split045) C

theorem conditions_of_bridge (v : Fin 6 → Int) (h : PositiveSix v) {C : Int}
    (bridge : Bridge C) : Conditions v C := by
  have p := permuted_of_bridge v h bridge
  refine ⟨p id ?_ ?_,p split015 ?_ ?_,p split045 ?_ ?_⟩
  all_goals first | decide | unfold internallyOrdered; decide

theorem conditions_256 (v : Fin 6 → Int) (h : PositiveSix v) : Conditions v 256 :=
  conditions_of_bridge v h SixMinor.condition_of_grid

structure Gaps where
  a : Int
  b : Int
  m : Int
  d : Int
  e : Int

def Gaps.first (g : Gaps) : Six := ⟨g.a,g.b,g.a+g.b,g.d,g.e,g.d+g.e⟩
def Gaps.second (g : Gaps) : Six :=
  ⟨g.a,g.b+g.m+g.d+g.e,g.a+g.b+g.m+g.d+g.e,g.m,g.d,g.m+g.d⟩
def Gaps.third (g : Gaps) : Six :=
  ⟨g.a+g.b+g.m+g.d,g.e,g.a+g.b+g.m+g.d+g.e,g.b,g.m,g.b+g.m⟩
def Gaps.h₀ (g : Gaps) := g.b+2*g.m+2*g.d+2*g.e
def Gaps.h₁ (g : Gaps) := g.b+g.m+2*g.d+2*g.e
def Gaps.h₂ (g : Gaps) := g.m+2*g.d+2*g.e

structure Certificate where
  p₀ : Plane
  p₁ : Plane
  p₂ : Plane
  multiplier : Int

private def Certificate.cost (c : Certificate) (g : Gaps) :=
  c.p₀.k.dot g.first - c.p₀.slope*g.h₀ + (c.p₁.k.dot g.second - c.p₁.slope*g.h₁)
    + (c.p₂.k.dot g.third - c.p₂.slope*g.h₂)

private theorem decompose (c : Certificate) (g : Gaps) :
    c.cost g = g.a*c.cost ⟨1,0,0,0,0⟩+g.b*c.cost ⟨0,1,0,0,0⟩+g.m*c.cost ⟨0,0,1,0,0⟩+
      g.d*c.cost ⟨0,0,0,1,0⟩+g.e*c.cost ⟨0,0,0,0,1⟩ := by
  simp only [Certificate.cost,Gaps.first,Gaps.second,Gaps.third,Gaps.h₀,Gaps.h₁,Gaps.h₂,Six.dot]
  grind

def valid (C base W : Int) (q : Certificate) : Bool :=
  certified C base W q.p₀ && certified C base W q.p₁ && certified C base W q.p₂ &&
  decide (0≤q.multiplier ∧ q.cost ⟨1,0,0,0,0⟩ ≤ q.multiplier ∧
    q.cost ⟨0,1,0,0,0⟩ ≤ 2*q.multiplier ∧ q.cost ⟨0,0,1,0,0⟩ ≤ 3*q.multiplier ∧
    q.cost ⟨0,0,0,1,0⟩ ≤ 4*q.multiplier ∧ q.cost ⟨0,0,0,0,1⟩ ≤ 4*q.multiplier ∧
    q.multiplier*W ≤ q.p₀.intercept+q.p₁.intercept+q.p₂.intercept)

private theorem cost_limit (C base W : Int) (q : Certificate) (g : Gaps)
    (ha : 0≤g.a) (hb : 0≤g.b) (hm : 0≤g.m) (hd : 0≤g.d) (he : 0≤g.e)
    (budget : g.a+2*g.b+3*g.m+4*g.d+4*g.e≤W)
    (ok : valid C base W q=true) : q.cost g≤q.p₀.intercept+q.p₁.intercept+q.p₂.intercept := by
  rcases Bool.and_eq_true_iff.mp ok with ⟨_,v⟩
  rcases of_decide_eq_true v with ⟨p,aa,bb,mm,dd,ee,ii⟩
  have a := Int.mul_nonneg ha (show 0≤q.multiplier-q.cost ⟨1,0,0,0,0⟩ by omega)
  have b := Int.mul_nonneg hb (show 0≤2*q.multiplier-q.cost ⟨0,1,0,0,0⟩ by omega)
  have m := Int.mul_nonneg hm (show 0≤3*q.multiplier-q.cost ⟨0,0,1,0,0⟩ by omega)
  have d := Int.mul_nonneg hd (show 0≤4*q.multiplier-q.cost ⟨0,0,0,1,0⟩ by omega)
  have e := Int.mul_nonneg he (show 0≤4*q.multiplier-q.cost ⟨0,0,0,0,1⟩ by omega)
  have w := Int.mul_nonneg p (show 0≤W-(g.a+2*g.b+3*g.m+4*g.d+4*g.e) by omega)
  rw [decompose]
  grind

private def factors (v : Fin 6 → Int) : Six := ⟨v 1-v 0,v 2-v 1,v 2-v 0,v 4-v 3,v 5-v 4,v 5-v 3⟩

private theorem packed (v : Fin 6 → Int) {C : Int} (cond : MinorBounds.MinorCondition v C) :
    condition C (v 0+v 3) (factors v) := by
  intro L hl low
  rcases cond L hl low with big|small
  · exact Or.inl big
  · right
    change C*L^10≤3*((v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3))
    simpa only [Int.mul_assoc] using small

/-- Any verified coefficients exclude the entire proposed cap. It suffices to obtain
    the three grid inequalities under the cap, allowing stronger local estimates. -/
theorem exclude (v : Fin 6 → Int) (h : PositiveSix v) {S F C : Int}
    (cond : v 5≤F → Conditions v C) (frontier : S≤v 0+v 1+v 2+v 3)
    (q : Certificate) (ok : valid C (S-2*F) (4*F-S) q=true) : F<v 5 := by
  apply Classical.byContradiction
  intro hn
  have specs := cond (by omega)
  have h01 := h.2.1 0 1 (by decide); have h12 := h.2.1 1 2 (by decide)
  have h23 := h.2.1 2 3 (by decide); have h34 := h.2.1 3 4 (by decide)
  have h45 := h.2.1 4 5 (by decide)
  let g : Gaps := ⟨v 1-v 0,v 2-v 1,v 3-v 2,v 4-v 3,v 5-v 4⟩
  let base := S-2*F; let W := 4*F-S
  have lim := cost_limit C base W q g (by dsimp [g]; omega) (by dsimp [g]; omega)
    (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g,W]; omega) ok
  have b₀ : condition C (v 0+v 3) g.first := by
    have eq : factors v=g.first := by ext <;> dsimp [factors,Gaps.first,g] <;> omega
    exact eq ▸ packed v specs.first
  have b₁ : condition C (v 0+v 2) g.second := by
    have vals : split015 0=0 ∧ split015 1=1 ∧ split015 2=5 ∧ split015 3=2 ∧ split015 4=3 ∧ split015 5=4 := by decide
    rcases vals with ⟨s₀,s₁,s₂,s₃,s₄,s₅⟩
    have eq : factors (v ∘ split015)=g.second := by
      ext <;> simp only [factors,Gaps.second,g,Function.comp_apply,s₀,s₁,s₂,s₃,s₄,s₅] <;> omega
    exact eq ▸ packed _ specs.second
  have b₂ : condition C (v 0+v 1) g.third := by
    have vals : split045 0=0 ∧ split045 1=4 ∧ split045 2=5 ∧ split045 3=1 ∧ split045 4=2 ∧ split045 5=3 := by decide
    rcases vals with ⟨s₀,s₁,s₂,s₃,s₄,s₅⟩
    have eq : factors (v ∘ split045)=g.third := by
      ext <;> simp only [factors,Gaps.third,g,Function.comp_apply,s₀,s₁,s₂,s₃,s₄,s₅] <;> omega
    exact eq ▸ packed _ specs.third
  have certs := ok
  simp only [valid,Bool.and_eq_true] at certs
  have f₀ := cost_bound C base W q.p₀ g.first (v 0+v 3) g.h₀ certs.1.1.1 b₀
    (by dsimp [Six.nonneg,Gaps.first,g]; omega) (by dsimp [Gaps.h₀,g]; omega)
    (by dsimp [Gaps.h₀,W,g]; omega) (by dsimp [base,Gaps.h₀,g]; omega)
    (by dsimp [W,Gaps.first,g]; omega) (by dsimp [W,Gaps.first,g]; omega)
  have f₁ := cost_bound C base W q.p₁ g.second (v 0+v 2) g.h₁ certs.1.1.2 b₁
    (by dsimp [Six.nonneg,Gaps.second,g]; omega) (by dsimp [Gaps.h₁,g]; omega)
    (by dsimp [Gaps.h₁,W,g]; omega) (by dsimp [base,Gaps.h₁,g]; omega)
    (by dsimp [W,Gaps.second,g]; omega) (by dsimp [W,Gaps.second,g]; omega)
  have f₂ := cost_bound C base W q.p₂ g.third (v 0+v 1) g.h₂ certs.1.2 b₂
    (by dsimp [Six.nonneg,Gaps.third,g]; omega) (by dsimp [Gaps.h₂,g]; omega)
    (by dsimp [Gaps.h₂,W,g]; omega) (by dsimp [base,Gaps.h₂,g]; omega)
    (by dsimp [W,Gaps.third,g]; omega) (by dsimp [W,Gaps.third,g]; omega)
  unfold Certificate.cost at lim
  omega

end PairwiseSquares.AllPartitions
