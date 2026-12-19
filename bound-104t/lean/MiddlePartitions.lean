import AllPartitions

/-! Weighted gap certificates using both the smallest and middle cross sums. -/
namespace PairwiseSquares.MiddlePartitions
open AllPartitions PartitionAMGM

def factors (v : Fin 6 → Int) : Six :=
  ⟨v 1-v 0,v 2-v 1,v 2-v 0,v 4-v 3,v 5-v 4,v 5-v 3⟩

def ProductCondition (v : Fin 6 → Int) (C : Int) : Prop :=
  ∀ L : Int, 0<L → 0<v 0+v 3 → L^4≤(v 0+v 3)*(v 1+v 4) → C*L^10≤3*(factors v).prod

private theorem monoMul {a b c d : Int} (ha : 0≤a) (hc : 0≤c) (ab : a≤b) (cd : c≤d) :
    a*c≤b*d := by
  have := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤d by omega)
  have := Int.mul_nonneg ha (show 0≤d-c by omega)
  grind

/-- In the range used here, A + 12t/25 is below the geometric mean of A and A+t. -/
private theorem geometric {L A t : Int} (pos : 0<L) (ht : 0≤t)
    (range : 144*t≤25*A) (low : L*L≤A+(12*t)/25) : L^4≤A*(A+t) := by
  have step : 25*(L*L)≤25*A+12*t := by omega
  have nL : 0≤25*(L*L) := by have := Int.mul_nonneg (Int.le_of_lt pos) (Int.le_of_lt pos); omega
  have bound := monoMul nL nL step step
  have extra := Int.mul_nonneg ht (show 0≤25*A-144*t by omega)
  grind

private def cost (q : Certificate) (g : Gaps) : Int :=
  25*(q.p₀.k.dot g.first - q.p₀.slope*g.h₀ +
     (q.p₁.k.dot g.second - q.p₁.slope*g.h₁) + (q.p₂.k.dot g.third - q.p₂.slope*g.h₂)) -
  12*(q.p₀.slope*(g.first.x+g.first.u) + q.p₁.slope*(g.second.x+g.second.u) +
    q.p₂.slope*(g.third.x+g.third.u))

private theorem decompose (q : Certificate) (g : Gaps) :
    cost q g = g.a*cost q ⟨1,0,0,0,0⟩+g.b*cost q ⟨0,1,0,0,0⟩+g.m*cost q ⟨0,0,1,0,0⟩+
      g.d*cost q ⟨0,0,0,1,0⟩+g.e*cost q ⟨0,0,0,0,1⟩ := by
  simp only [cost,Gaps.first,Gaps.second,Gaps.third,Gaps.h₀,Gaps.h₁,Gaps.h₂,Six.dot]
  grind

def valid (C base W : Int) (q : Certificate) : Bool :=
  certified C base W q.p₀ && certified C base W q.p₁ && certified C base W q.p₂ &&
  decide (0<base ∧ 144*W≤25*base ∧ 0≤q.multiplier ∧ cost q ⟨1,0,0,0,0⟩ ≤ q.multiplier ∧
    cost q ⟨0,1,0,0,0⟩ ≤ 2*q.multiplier ∧ cost q ⟨0,0,1,0,0⟩ ≤ 3*q.multiplier ∧
    cost q ⟨0,0,0,1,0⟩ ≤ 4*q.multiplier ∧ cost q ⟨0,0,0,0,1⟩ ≤ 4*q.multiplier ∧
    q.multiplier*W + 24*(q.p₀.slope+q.p₁.slope+q.p₂.slope) ≤
      25*(q.p₀.intercept+q.p₁.intercept+q.p₂.intercept))

private theorem cost_limit (C base W : Int) (q : Certificate) (g : Gaps)
    (ha : 0≤g.a) (hb : 0≤g.b) (hm : 0≤g.m) (hd : 0≤g.d) (he : 0≤g.e)
    (budget : g.a+2*g.b+3*g.m+4*g.d+4*g.e≤W)
    (ok : valid C base W q=true) : cost q g + 24*(q.p₀.slope+q.p₁.slope+q.p₂.slope) ≤
      25*(q.p₀.intercept+q.p₁.intercept+q.p₂.intercept) := by
  rcases Bool.and_eq_true_iff.mp ok with ⟨_,v⟩
  rcases of_decide_eq_true v with ⟨_,_,p,aa,bb,mm,dd,ee,ii⟩
  have a := Int.mul_nonneg ha (show 0≤q.multiplier-cost q ⟨1,0,0,0,0⟩ by omega)
  have b := Int.mul_nonneg hb (show 0≤2*q.multiplier-cost q ⟨0,1,0,0,0⟩ by omega)
  have m := Int.mul_nonneg hm (show 0≤3*q.multiplier-cost q ⟨0,0,1,0,0⟩ by omega)
  have d := Int.mul_nonneg hd (show 0≤4*q.multiplier-cost q ⟨0,0,0,1,0⟩ by omega)
  have e := Int.mul_nonneg he (show 0≤4*q.multiplier-cost q ⟨0,0,0,0,1⟩ by omega)
  have w := Int.mul_nonneg p (show 0≤W-(g.a+2*g.b+3*g.m+4*g.d+4*g.e) by omega)
  rw [decompose]
  grind

private theorem one (v : Fin 6 → Int) {C base W : Int} (p : Plane) (f : Six) (b : Int)
    (hp : ProductCondition v C) (eq : f=factors v)
    (cert : certified C base W p=true) (hpbase : 0<base) (region : 144*W≤25*base)
    (hf : f.nonneg) (low : base+b≤v 0+v 3) (bl : 0≤b)
    (top : b+12*(f.x+f.u)/25≤W) (tcap : f.x+f.u≤W) (zcap : f.z≤W) (wcap : f.w≤W) :
    25*p.intercept-24*p.slope <
      25*(p.k.dot f-p.slope*b)-12*p.slope*(f.x+f.u) := by
  have slope := (of_decide_eq_true (Bool.and_eq_true_iff.mp cert).1).2.1
  have t0 : 0≤f.x+f.u := by rcases hf with ⟨hx,_,_,hu,_,_⟩; omega
  have tval : v 1+v 4 = v 0+v 3+(f.x+f.u) := by rw [eq]; unfold factors; dsimp; omega
  let mid := 12*(f.x+f.u)/25
  have con : condition C (v 0+v 3+mid) f := by
    intro L positive limit
    right
    have q := geometric positive t0 (by omega) limit
    rw [←tval] at q
    simpa only [eq] using hp L positive (by omega) q
  have z := cost_bound C base W p f (v 0+v 3+mid) (b+mid) cert con hf
    (by dsimp [mid]; omega) top (by omega) zcap wcap
  have r := Int.mul_nonneg slope (show 0≤25*mid+24-12*(f.x+f.u) by dsimp [mid]; omega)
  grind

theorem exclude (v : Fin 6 → Int) (h : PositiveSix v) {S F C : Int}
    (bridge : GridBridge (fun u => ProductCondition u C))
    (frontier : S≤v 0+v 1+v 2+v 3)
    (q : Certificate) (ok : valid C (S-2*F) (4*F-S) q=true) : F<v 5 := by
  apply Classical.byContradiction
  intro hn
  have h01 := h.2.1 0 1 (by decide); have h12 := h.2.1 1 2 (by decide)
  have h23 := h.2.1 2 3 (by decide); have h34 := h.2.1 3 4 (by decide); have h45 := h.2.1 4 5 (by decide)
  let g : Gaps := ⟨v 1-v 0,v 2-v 1,v 3-v 2,v 4-v 3,v 5-v 4⟩
  let base := S-2*F; let W := 4*F-S
  have lim := cost_limit C base W q g (by dsimp [g]; omega) (by dsimp [g]; omega)
    (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g,W]; omega) ok
  have certs := ok
  simp only [valid,Bool.and_eq_true] at certs
  have pp := of_decide_eq_true certs.2
  have p := permuted_grid v h bridge
  have c₀ : ProductCondition v C := p id (by decide) (by unfold internallyOrdered; decide)
  have c₁ := p split015 (by decide) (by unfold internallyOrdered; decide)
  have c₂ := p split045 (by decide) (by unfold internallyOrdered; decide)
  have f₀ := one v q.p₀ g.first g.h₀ c₀ (by ext <;> dsimp [factors,Gaps.first,g] <;> omega)
    certs.1.1.1 pp.1 pp.2.1 (by dsimp [Six.nonneg,Gaps.first,g]; omega)
    (by dsimp [base,Gaps.h₀,g]; omega) (by dsimp [Gaps.h₀,g]; omega)
    (by dsimp [Gaps.h₀,Gaps.first,W,g]; omega) (by dsimp [Gaps.first,W,g]; omega)
    (by dsimp [Gaps.first,W,g]; omega) (by dsimp [Gaps.first,W,g]; omega)
  have f₁ := one (v ∘ split015) q.p₁ g.second g.h₁ c₁ (by
    change g.second=⟨v 1-v 0,v 5-v 1,v 5-v 0,v 3-v 2,v 4-v 3,v 4-v 2⟩
    ext <;> dsimp [Gaps.second,g] <;> omega)
    certs.1.1.2 pp.1 pp.2.1 (by dsimp [Six.nonneg,Gaps.second,g]; omega)
    (by change base+g.h₁≤v 0+v 2; dsimp [base,Gaps.h₁,g]; omega) (by dsimp [Gaps.h₁,g]; omega)
    (by dsimp [Gaps.h₁,Gaps.second,W,g]; omega) (by dsimp [Gaps.second,W,g]; omega)
    (by dsimp [Gaps.second,W,g]; omega) (by dsimp [Gaps.second,W,g]; omega)
  have f₂ := one (v ∘ split045) q.p₂ g.third g.h₂ c₂ (by
    change g.third=⟨v 4-v 0,v 5-v 4,v 5-v 0,v 2-v 1,v 3-v 2,v 3-v 1⟩
    ext <;> dsimp [Gaps.third,g] <;> omega)
    certs.1.2 pp.1 pp.2.1 (by dsimp [Six.nonneg,Gaps.third,g]; omega)
    (by change base+g.h₂≤v 0+v 1; dsimp [base,Gaps.h₂,g]; omega) (by dsimp [Gaps.h₂,g]; omega)
    (by dsimp [Gaps.h₂,Gaps.third,W,g]; omega) (by dsimp [Gaps.third,W,g]; omega)
    (by dsimp [Gaps.third,W,g]; omega) (by dsimp [Gaps.third,W,g]; omega)
  unfold cost at lim
  grind

end PairwiseSquares.MiddlePartitions
