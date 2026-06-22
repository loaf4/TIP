package tip.analysis

import tip.ast._
import tip.lattices._
import tip.ast.AstNodeData.{AstNodeWithDeclaration, DeclarationData}
import tip.solvers._
import tip.cfg._

import scala.collection.immutable.Set

/**
  * Base class for reaching definitions analysis.
  */
abstract class ReachingDefAnalysis(cfg: IntraproceduralProgramCfg)(implicit declData: DeclarationData) extends FlowSensitiveAnalysis(true) {

  val lattice: MapLattice[CfgNode, PowersetLattice[AAssignStmt]] = new MapLattice(new PowersetLattice())

  val domain: Set[CfgNode] = cfg.nodes

  NoPointers.assertContainsProgram(cfg.prog)
  NoRecords.assertContainsProgram(cfg.prog)

  def transfer(n: CfgNode, s: lattice.sublattice.Element): lattice.sublattice.Element =
    n match {
      case r: CfgStmtNode =>
        r.data match {
          case as @ AAssignStmt(id: AIdentifier, _, _) =>
            s.filterNot {
              case AAssignStmt(other: AIdentifier, _, _) => other.declaration == id.declaration
              case _ => false
            } + as
          case _ => s
        }
      case _ => s
    }
}

/**
  * Reaching definitions analysis that uses the simple fixpoint solver.
  */
class ReachingDefAnalysisSimpleSolver(cfg: IntraproceduralProgramCfg)(implicit declData: DeclarationData)
    extends ReachingDefAnalysis(cfg)
    with SimpleMapLatticeFixpointSolver[CfgNode]
    with ForwardDependencies

/**
  * Reaching definitions analysis that uses the worklist solver.
  */
class ReachingDefAnalysisWorklistSolver(cfg: IntraproceduralProgramCfg)(implicit declData: DeclarationData)
    extends ReachingDefAnalysis(cfg)
    with SimpleWorklistFixpointSolver[CfgNode]
    with ForwardDependencies
