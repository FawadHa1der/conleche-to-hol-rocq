(** Full finite-fuel execution of the actual guarded-input/checked-ROM
    literal matcher. Both early mismatch and complete match preserve state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchCode AguaLFrontMatchIteration.
Import ListNotations X64Words AguaL AguaLFrontMatchCode AguaLFrontMatchIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchExecution.
Local Opaque word byte U W B UB add eqb.
Theorem match_loop p fuel table s q t :exec p fuel(matchLoop table)s=Ok(q,t) ->
 matchFuel fuel(heap s)table(locals s 0%nat)(locals s 1%nat)(locals s 2%nat)(locals s 3%nat)=
 Some(matchReturn q) /\ heap t=heap s /\ (q=Normal \/ q=Returned[W 0]).
Proof.
 revert s q t;induction fuel as[|fuel IH];intros s q t Run;[discriminate|].
 change(step p(exec p fuel)(matchLoop table)s=Ok(q,t))in Run.
 unfold matchLoop in Run;cbn[step evalC evalE evalCmp bind]in Run.
 destruct(U(locals s 3%nat)<?U(locals s 2%nat))eqn:Inside;cbn[bind]in Run.
 - destruct(step p(exec p fuel)(matchBody table)s)as[[r u]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(match_body p(exec p fuel)table s r u Body)as[Heap Post].
   cbn[matchFuel];rewrite Inside.
   destruct(matchEqual(heap s)table(locals s 0%nat)(locals s 1%nat)(locals s 3%nat)).
   + destruct Post as[Signal [Index [Offset [Count Cursor]]]];subst r.
     change(exec p fuel(matchLoop table)u=Ok(q,t))in Run.
     destruct(IH u q t Run)as[Model [Final Kind]].
     rewrite Heap,Index,Offset,Count,Cursor in Model;repeat split;auto;congruence.
   + subst r;inversion Run;subst;cbn[matchReturn hd];repeat split;auto.
 - inversion Run;subst;cbn[matchFuel];rewrite Inside;repeat split;auto.
Qed.
Theorem match_invoke p fuel name table s index offset count values final :
 lookup p name=Some(exactMatch table) ->
 invoke p(exec p fuel)name[index;offset;count]s=Ok(values,final) ->
 exists value,values=[value] /\ matchFuel fuel(heap s)table index offset count(W 0)=Some value /\ final=s.
Proof.
 intros Lookup Run;unfold invoke in Run;rewrite Lookup in Run.
 destruct fuel as[|fuel];[discriminate|].
 change(bind(step p(exec p fuel)(Seq(matchLoop table)(Return[Const(W 1)]))
 (State(heap s)(localsInit[index;offset;count])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 cbn[step]in Run.
 destruct(step p(exec p fuel)(matchLoop table)(State(heap s)(localsInit[index;offset;count])))as[[q t]|error]eqn:Loop;
 cbn[bind]in Run;[|discriminate].
 destruct(match_loop p(Datatypes.S fuel)table(State(heap s)(localsInit[index;offset;count]))q t Loop)
 as[Model [Heap Kind]];cbn[heap locals localsInit nth]in Model,Heap.
 destruct Kind as[Normal|Mismatch];subst q.
 - cbn[step evalArgs evalE bind retVal]in Run;cbn[matchReturn]in Model.
   inversion Run;subst;eexists;split;[reflexivity|split;[exact Model|rewrite Heap;destruct s;reflexivity]].
 - cbn[bind retVal]in Run;cbn[matchReturn hd]in Model.
   inversion Run;subst;eexists;split;[reflexivity|split;[exact Model|rewrite Heap;destruct s;reflexivity]].
Qed.
End AguaLFrontMatchExecution.
Print Assumptions AguaLFrontMatchExecution.match_invoke.
