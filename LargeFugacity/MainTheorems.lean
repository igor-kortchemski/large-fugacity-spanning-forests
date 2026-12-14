module

public import LargeFugacity.OrderAssembly
public import LargeFugacity.ResponseInduction
public import LargeFugacity.CompletionAssembly
public import LargeFugacity.LeafCompletion
public import LargeFugacity.AuxIteration
public import LargeFugacity.SharpOddTransfer

/-!
# Main theorems

Final exports of the results of `large_fugacity.tex` proved so far.
-/

@[expose] public section

namespace LargeFugacity

/-- The singleton Rayleigh response of `lem:coefficient`, from Proposition 4.2. -/
theorem singletonResponse : OrderAssembly.SingletonResponse :=
  fun G w e _ hconn hw hef => ResponseInduction.singleton_response G w e hconn hw hef

/-- The order bound of Theorem 1.2 (`thm:order`), first part. -/
theorem orderBound : OrderBound :=
  OrderAssembly.orderBound_of_response singletonResponse

/-- Theorem 1.1 (`thm:main`). -/
theorem largeFugacity : MainTarget :=
  OrderAssembly.mainTarget_of_response singletonResponse

/-- Theorem 1.3 (`thm:cubic`): the cubic equivalence. -/
theorem cubicEquivalence : CubicTarget :=
  CompletionAssembly.cubicTarget_of_hyps LeafCompletion.leafBalanceHyp
    AuxIteration.auxIterationHyp

/-- Theorem 1.2 (`thm:order`): the order bound and its sharpness. -/
theorem decayOrder : OrderTarget :=
  ⟨orderBound, SharpOddTransfer.sharpness⟩

end LargeFugacity
