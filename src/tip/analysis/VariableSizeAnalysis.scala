package tip.analysis

import tip.cfg._
import tip.ast.AstNodeData.DeclarationData
import tip.lattices.IntervalLattice.{IntNum, MInf, Num, PInf}
import tip.lattices._
import tip.solvers._

/**
  * The minimal machine type able to hold a variable's value.
  */
object VarSize extends Enumeration {
  val Bool, Byte, Char, Int, BigInt, Any = Value
}

/**
  * Value lattice for the variable-size analysis.
  */
object VariableSizeLattice extends LatticeWithOps {

  import VarSize._

  /**
    * An abstract value: an interval, displayed as its minimal machine type.
    */
  case class Sized(interval: IntervalLattice.Element) {
    override def toString: String = sizeOf(interval).toString.toLowerCase
  }

  type Element = Sized

  val bottom: Element = Sized(IntervalLattice.bottom)

  override def top: Element = Sized(IntervalLattice.top)

  def lub(x: Element, y: Element): Element = Sized(IntervalLattice.lub(x.interval, y.interval))

  def num(i: Int): Element = Sized(IntervalLattice.num(i))

  def plus(a: Element, b: Element): Element = Sized(IntervalLattice.plus(a.interval, b.interval))

  def minus(a: Element, b: Element): Element = Sized(IntervalLattice.minus(a.interval, b.interval))

  def times(a: Element, b: Element): Element = Sized(IntervalLattice.times(a.interval, b.interval))

  def div(a: Element, b: Element): Element = Sized(IntervalLattice.div(a.interval, b.interval))

  def eqq(a: Element, b: Element): Element = Sized(IntervalLattice.eqq(a.interval, b.interval))

  def gt(a: Element, b: Element): Element = Sized(IntervalLattice.gt(a.interval, b.interval))

  private def fits(l: Num, u: Num, lo: Int, hi: Int): Boolean = {
    val lowOk = l match { case MInf => false; case PInf => true; case IntNum(v) => v >= lo }
    val highOk = u match { case PInf => false; case MInf => true; case IntNum(v) => v <= hi }
    lowOk && highOk
  }

  def sizeOf(x: IntervalLattice.Element): VarSize.Value =
    x match {
      case IntervalLattice.EmptyInterval => Any // bottom: no information
      case (l, u) =>
        if (fits(l, u, 0, 1)) Bool
        else if (fits(l, u, -128, 127)) Byte
        else if (fits(l, u, 0, 65535)) Char
        else
          (l, u) match {
            case (IntNum(_), IntNum(_)) => Int // both bounds finite => fits 32-bit int
            case _ => BigInt // an infinite bound => needs bigint
          }
    }
}

/**
  * Widening for the variable-size analysis.
  */
trait VariableSizeWidening extends ValueAnalysisMisc with Dependencies[CfgNode] {

  import tip.cfg.CfgOps._

  val cfg: ProgramCfg

  val valuelattice: VariableSizeLattice.type

  val liftedstatelattice: LiftLattice[statelattice.type]

  private val B = cfg.nodes.flatMap { n =>
    n.appearingConstants.map { x =>
      IntNum(x.value): Num
    } + MInf + PInf
  }

  def loophead(n: CfgNode): Boolean = indep(n).exists(cfg.rank(_) > cfg.rank(n))

  private def minB(b: Num) = B.filter(b <= _).min

  private def maxB(a: Num) = B.filter(_ <= a).max

  def widenInterval(x: IntervalLattice.Element, y: IntervalLattice.Element): IntervalLattice.Element =
    (x, y) match {
      case (IntervalLattice.EmptyInterval, _) => y
      case (_, IntervalLattice.EmptyInterval) => x
      case ((l1, h1), (l2, h2)) => (if (l2 < l1) maxB(l2) else l1, if (h1 < h2) minB(h2) else h1)
    }

  def widen(x: liftedstatelattice.Element, y: liftedstatelattice.Element): liftedstatelattice.Element =
    (x, y) match {
      case (liftedstatelattice.Bottom, _) => y
      case (_, liftedstatelattice.Bottom) => x
      case (liftedstatelattice.Lift(xm), liftedstatelattice.Lift(ym)) =>
        liftedstatelattice.Lift(declaredVars.map { v =>
          v -> VariableSizeLattice.Sized(widenInterval(xm(v).interval, ym(v).interval))
        }.toMap)
    }
}

object VariableSizeAnalysis {

  object Intraprocedural {

    /**
      * Variable-size analysis, using the worklist solver with reachability and widening.
      */
    class WorklistSolverWithWidening(cfg: IntraproceduralProgramCfg)(implicit declData: DeclarationData)
        extends IntraprocValueAnalysisWorklistSolverWithReachability(cfg, VariableSizeLattice)
        with WorklistFixpointSolverWithReachabilityAndWidening[CfgNode]
        with VariableSizeWidening
  }
}
