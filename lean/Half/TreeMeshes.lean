import Half.TreeMesh0
import Half.TreeMesh1
import Half.TreeMesh2
import Half.TreeMesh3
import Half.TreeMesh4

namespace Halfspace.Two.Trees
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem weights_ok (i : Nat) : MeshOK (weights i) := by
  unfold weights
  split
  · exact mesh0
  split
  · exact mesh1
  split
  · exact mesh2
  split
  · exact mesh3
  · exact mesh4

end Halfspace.Two.Trees
