import MiddlePartitions

/-! Integer certificates for the weighted three-partition bounds. -/
namespace PairwiseSquares.MiddlePartitionCertificates
open AllPartitions

private def floorData : Certificate :=
  ⟨⟨⟨261166,639949,185474,1149227,1383581,627781⟩,568266211863633057,50466⟩,
   ⟨⟨63857,70470,33500,778446,280992,206465⟩,139624725944918884,12399⟩,
   ⟨⟨27724,252241,24979,116669,580433,97143⟩,103797180769697853,9217⟩,14052516⟩

set_option maxHeartbeats 0 in
private theorem floorValid : MiddlePartitions.valid 1024 (20000000000000-2*5361000000000) (4*5361000000000-20000000000000) floorData=true := by decide

private def capData : Certificate :=
  ⟨⟨⟨261346,639948,185564,1148239,1384072,627587⟩,967152890979276831,45435⟩,
   ⟨⟨63839,70384,33476,776654,280482,206064⟩,237290307869138503,11147⟩,
   ⟨⟨27775,252740,25025,116858,580591,97279⟩,176909135502292432,8311⟩,14146909⟩

set_option maxHeartbeats 0 in
private theorem capValid : MiddlePartitions.valid 1024 (37559000000000-2*10000000000000) (4*10000000000000-37559000000000) capData=true := by decide

theorem largest_of_bridge (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000≤v 0+v 1+v 2+v 3)
    (bridge : GridBridge (fun u => MiddlePartitions.ProductCondition u 1024)) : 5361000000000<v 5 :=
  MiddlePartitions.exclude v h bridge frontier floorData floorValid

theorem cutoff_of_bridge (v : Fin 6 → Int) (h : PositiveSix v)
    (bound : v 5≤10_000_000_000_000)
    (bridge : GridBridge (fun u => MiddlePartitions.ProductCondition u 1024)) :
    v 0+v 1+v 2+v 3<37559000000000 := by
  apply Classical.byContradiction
  intro hn
  have f : 37559000000000≤v 0+v 1+v 2+v 3 := by omega
  have := MiddlePartitions.exclude v h bridge f capData capValid
  omega

end PairwiseSquares.MiddlePartitionCertificates
