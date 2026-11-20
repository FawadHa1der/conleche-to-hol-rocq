(** Application selection on the six computed parser words, with the
    original caller frame restored exactly across nested calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontLineApplyRun.
Import ListNotations X64Words AguaL AguaLFrontLineApplyRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineSelectedRun.
Definition frontLineReturn next(r:result(list word*state)):=
 match r with Error e=>Error e|Ok(_,after)=>Ok([W 1;next],after)end.
Definition frontLineSelected p k declName recName exprName start values s:=
 let tag:=nth 1 values(W 0)in
 if U tag=?0 then invoke p k declName[add start(W 1)]s else
 if U tag<=?7 then invoke p k recName[nth 1 values(W 0);nth 2 values(W 0);nth 3 values(W 0);nth 4 values(W 0);nth 5 values(W 0)]s else
 invoke p k exprName[nth 1 values(W 0);nth 2 values(W 0);nth 3 values(W 0);nth 4 values(W 0);nth 5 values(W 0)]s.
Local Opaque word byte U W.
Lemma front_line_call_restore p k name args s ls next:
 (r<-invoke p k name args(State(heap s)ls);;
 let '(values,after):=r in Ok([W 1;next],State(heap(setLocs after[1%nat]values))(locals s)))=
 frontLineReturn next(invoke p k name args s).
Proof.
 unfold invoke,frontLineReturn;cbn[heap].
 destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];cbn[bind setLocs setLoc heap];reflexivity.
Qed.
Local Opaque invoke.
Theorem front_line_finish_restore p k declName recName exprName s ls start ending j tag index a b c:
 ls 2%nat=ending->ls 3%nat=start->ls 4%nat=tag->ls 5%nat=index->ls 6%nat=a->ls 7%nat=b->ls 8%nat=c->
 (r<-frontLineFinishRun p k declName recName exprName(State(heap s)ls);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 frontLineReturn ending(frontLineSelected p k declName recName exprName start[j;tag;index;a;b;c]s).
Proof.
 intros End Start Tag Index A B C;unfold frontLineFinishRun,frontLineCall,frontLineSelected.
 cbn[locals nth];rewrite End,Start,Tag,Index,A,B,C.
 destruct(U tag=?0);[|destruct(U tag<=?7)].
 all:rewrite <-front_line_call_restore with(ls:=ls).
 all:match goal with |-context[invoke ?p ?k ?name ?args ?st]=>destruct(invoke p k name args st)as[[values after]|error]end;reflexivity.
Qed.
End AguaLFrontLineSelectedRun.
Print Assumptions AguaLFrontLineSelectedRun.front_line_finish_restore.
