(** Exact checked installation of the grown region header and live count
    before the incoming key is probed. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoGrowCode AguaLArenaMemoGrowModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowTail.
Local Opaque U W add evalBin memoGrowIncoming.
Theorem memo_grow_tail_prepared p k schema s r final : step p k (memoGrowTail schema) s=Ok(r,final) ->
  step p k (memoGrowIncoming (memoArray schema))
    (setHeap s (memoGrowMemory schema (heap s) (locals s 6) (locals s 7) (locals s 8) (locals s 5)))=Ok(r,final).
Proof.
  intro Run;unfold memoGrowTail in Run;cbn [step evalE bind] in Run.
  repeat match type of Run with context [bound ?i ?xs] =>
    destruct (bound i xs) eqn:?;cbn [bind heap locals setHeap] in Run;[|discriminate]
  end;exact Run.
Qed.
Print Assumptions memo_grow_tail_prepared.
End AguaLArenaMemoGrowTail.
