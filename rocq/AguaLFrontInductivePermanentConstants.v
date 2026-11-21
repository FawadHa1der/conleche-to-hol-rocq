(** The original straight-line constant stores execute as consecutive checked
    DIND writes. Successful execution cannot hide a failed physical store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductivePermanentWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductivePermanentWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentConstants.
Definition permanentIndex slot (offset:nat):=match offset with
 |O=>Var slot|Datatypes.S _=>Binary BAdd(Var slot)(Const(W(Z.of_nat offset)))end.
Fixpoint permanentConstants slot first values tail:=match values with
 |[]=>tail|value::rest=>Seq(St64 68(permanentIndex slot first)(Const value))
 (permanentConstants slot(Datatypes.S first)rest tail)end.
Local Opaque U W add.
Lemma permanent_index_eval slot first s:
 evalE(permanentIndex slot first)s=Ok(permanentAddress(locals s slot)first).
Proof. destruct first;reflexivity. Qed.
Theorem permanent_constants_run p k slot values tail s signal final first:
 step p k(permanentConstants slot first values tail)s=Ok(signal,final)->
 step p k tail(State(permanentWords(heap s)(locals s slot)first values)(locals s))=Ok(signal,final).
Proof.
 revert s first;induction values as[|value rest IH];intros s first Run.
 - destruct s;exact Run.
 - cbn[permanentConstants step]in Run;rewrite permanent_index_eval in Run;cbn[evalE bind]in Run.
   destruct(bound(permanentAddress(locals s slot)first)(words(heap s)(tier0 68)))eqn:Bound;cbn[bind]in Run;[|discriminate].
   specialize(IH _ _ Run);exact IH.
Qed.
End AguaLFrontInductivePermanentConstants.
Print Assumptions AguaLFrontInductivePermanentConstants.permanent_constants_run.
