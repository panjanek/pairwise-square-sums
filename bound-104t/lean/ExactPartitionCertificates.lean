import AllPartitions

/-! Integer certificates for the weighted three-partition bounds. -/
namespace PairwiseSquares.ExactPartitionCertificates
open AllPartitions

private def floorData : Certificate :=
  ⟨⟨⟨248658,662900,180828,1150895,1426379,636957⟩,569718754778266326,50526⟩,
   ⟨⟨61950,73596,33637,812300,286732,211925⟩,142306799971267299,12620⟩,
   ⟨⟨26056,249220,23590,115823,569670,96253⟩,101092645098037087,8965⟩,574797⟩

set_option maxHeartbeats 0 in
private theorem floorValid : valid 1024 (20000000000000-2*5353600000000) (4*5353600000000-20000000000000) floorData=true := by decide

private def capData : Certificate :=
  ⟨⟨⟨250106,660448,181408,1149563,1422366,635748⟩,970589449582995731,45472⟩,
   ⟨⟨62137,73179,33604,806903,285599,210938⟩,241696831102852792,11323⟩,
   ⟨⟨26272,249999,23773,116082,570853,96466⟩,172977912872280180,8104⟩,577300⟩

set_option maxHeartbeats 0 in
private theorem capValid : valid 1024 (37611300000000-2*10000000000000) (4*10000000000000-37611300000000) capData=true := by decide

theorem largest_of_conditions (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000≤v 0+v 1+v 2+v 3)
    (conds : v 5≤5353600000000 → Conditions v 1024) : 5353600000000<v 5 :=
  exclude v h conds frontier floorData floorValid

theorem cutoff_of_conditions (v : Fin 6 → Int) (h : PositiveSix v)
    (bound : v 5≤10_000_000_000_000)
    (conds : 37611300000000≤v 0+v 1+v 2+v 3 → Conditions v 1024) :
    v 0+v 1+v 2+v 3<37611300000000 := by
  apply Classical.byContradiction
  intro hn
  have f : 37611300000000≤v 0+v 1+v 2+v 3 := by omega
  have := exclude v h (fun _ => conds f) f capData capValid
  omega

end PairwiseSquares.ExactPartitionCertificates
