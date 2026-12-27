import Half.TreeRule
import Half.TreeTables
import Half.TreeMeshes

/-! # All premises of the packed checker except the tree itself -/
namespace Halfspace.Two.Trees

theorem ready : Valid (rule weights table) := valid weights_ok table_ok

end Halfspace.Two.Trees
